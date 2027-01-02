"""Static, restricted program front ends. No source is executed.

A program has exactly one output convention. The only lowering operation is
Program.bind, after validation of output ownership, shape and state bindings.
"""
from dataclasses import dataclass
from enum import Enum
import ast
import re

from math3 import need, Q
from translation8 import column, validate, confirm_outputs
from binding5 import check_names, check_source

LANGUAGES = {'python','r','julia','matlab'}
FUNCS = {'sin','cos','exp','log'}
IDENT = r'[A-Za-z][A-Za-z0-9_]*'
HEADER = {
    'matlab': rf'function\s+dydt\s*=\s*{IDENT}\s*\(\s*t\s*,\s*y\s*(?:,\s*p\s*)?\)',
    'julia': rf'function\s+{IDENT}!?\s*\(\s*du\s*,\s*u\s*,\s*(?:p\s*,\s*)?t\s*\)',
    'r': rf'{IDENT}\s*(?:<-|=)\s*function\s*\(\s*t\s*,\s*state\s*(?:,\s*p\s*)?\)\s*\{{',
}
ARRAY = {'matlab':'y','julia':'u','r':'state'}
TARGET = {'matlab':'dydt','julia':'du','r':'dstate'}


class Form(Enum):
    NAMED = 'named equations'
    MUTATE = 'indexed writes'
    COLUMN = 'MATLAB column'
    LIST = 'R terminal list'
    RETURN = 'Python return'


@dataclass(frozen=True)
class Output:
    slot: int                 # zero based, independent of any display label
    target: str              # literal left side or return position
    expr: str
    line: int
    span: tuple=()


@dataclass(frozen=True)
class Program:
    lang: str
    form: Form
    outputs: tuple[Output,...]
    constants: tuple          # (name, exact value, line)
    labels: tuple = ()        # explicit names or Python unpack order
    array: str = ''
    wrapped: bool = False
    arguments: tuple = ()
    modules: tuple = ()

    def bind(self,names,external):
        need(isinstance(names,list) and names and all(isinstance(k,str) and
             re.fullmatch(IDENT,k) for k in names) and len(set(names))==len(names),'distinct state names required')
        need(isinstance(external,dict),'parameter object required')
        n=len(names)
        need(1<=n<=32,'expected 1 to 32 output coordinates')
        need(len(self.outputs)==n and {o.slot for o in self.outputs}==set(range(n)),
             'every output coordinate must be written exactly once')
        if self.labels:
            if self.form==Form.NAMED:
                need(set(self.labels)==set(names),'named derivative mismatch')
            else:
                need(tuple(names)==self.labels,'state unpack mismatch')
        params={}; lines={}
        for k,v,i in self.constants:
            need(k not in params and k not in self.arguments,'duplicate or shadowed constant')
            params[k]=v
            lines[k]=i
        if self.wrapped and self.lang!='python':
            need(not external,'declare wrapper constants in the source')
        if self.wrapped and self.lang=='python':
            need(set(external)==set(self.arguments[2:]),'bind exactly the scalar function arguments')
            need(not set(names).intersection(self.arguments),'ambiguous function argument')
        for k,v in external.items():
            need(k not in params and re.fullmatch(IDENT,k),'duplicate or invalid parameter')
            params[k]=str(Q(v))
        check_names(self.lang,params)
        reserved=FUNCS|set(self.modules)
        if self.array:reserved.add(self.array)
        if self.form in (Form.MUTATE,Form.COLUMN,Form.LIST):
            reserved.add(TARGET[self.lang])
        if self.wrapped and self.lang!='python':reserved.update(('t','p'))
        need(not (set(names)|reserved).intersection(params),'state, array or function shadowed')
        need(not set(params).intersection('d'+k for k in names),'parameter aliases a derivative target')
        # A bare R list is a scalar mathematical snippet only when it has no
        # state indexing. Within a function, free globals are never states.
        indexed = self.form in (Form.MUTATE,Form.COLUMN) or (
            self.form==Form.RETURN and not self.labels) or (
            self.form==Form.LIST and (self.wrapped or any('[' in o.expr for o in self.outputs)))
        check_names(self.lang,names)
        need('t' not in names and not set(names).intersection(FUNCS|set(self.modules)), 'reserved time or function alias')
        if not indexed:
            need(not set(names).intersection('d'+k for k in names),'state aliases derivative')
        eq={}; loc={}; origins={}
        for o in self.outputs:
            label=self.labels[o.slot] if self.form==Form.NAMED else names[o.slot]
            need(label not in eq,'duplicate output')
            candidate=_scalar(self,o,names,indexed,params)
            eq[label]=validate(o.expr,self.lang,self.array,indexed,names,params,self.modules,candidate)
            loc[label]='line '+str(o.line)
            origins[label]=dict(target=o.target,line=o.line,slot=names.index(label),expression=o.expr,
                                source_span=list(o.span),value_type="scalar")
        return eq,loc,params,lines,('indexed' if indexed else 'named'),dict(
            form=self.form.value,wrapped=self.wrapped,coordinates=origins,
            state_order=list(names),dimension=n,scalar_grammar=self.lang,
            literal_shape=[n,1] if self.form==Form.COLUMN else None,
            column_span_unit="zero-based half-open offsets in original line",
            structurally_validated=True,scalar_tree_agreement=True,translation_verified=False,runtime_verified=False)


def _scalar(program,out,names,indexed,params):
    """Resolve index nodes, never text fragments. Retain literal spellings."""
    raw=out.expr.strip()
    lang=program.lang
    need(0<len(raw)<=2048 and not any(x in raw for x in ('\n','\r','#','\\')),'one scalar per line')
    if lang=='python':
        need('^' not in raw,'Python uses **')
    else:
        need('**' not in raw,'use ^ for powers')
        if lang=='matlab':
            from ingest3 import power_groups
            power_groups(raw)
            raw=re.sub(r'\.([*/^])',r'\1',raw)
        raw=raw.replace('^','**')
    try:tree=ast.parse(raw,mode='eval')
    except (SyntaxError,RecursionError) as exc:raise ValueError('unsupported scalar syntax') from exc
    replacements=[]
    def replace(node,value):
        replacements.append((node.col_offset,node.end_col_offset,value))
    def index(node,arg):
        need(indexed and type(arg)==ast.Constant and type(arg.value)==int and
             re.fullmatch('[0-9]+',ast.get_source_segment(raw,arg)),'literal state index required')
        slot=arg.value-(lang!='python')
        need(0<=slot<len(names),'state index outside declared vector')
        replace(node,names[slot])
    def visit(node):
        if isinstance(node,ast.Subscript):
            need(lang in ('python','julia','r') and isinstance(node.value,ast.Name)
                 and node.value.id==program.array,'unexpected state object')
            index(node,node.slice)
        elif isinstance(node,ast.Call):
            need(len(node.args)==1 and not node.keywords,'unary call required')
            f=node.func
            if lang=='matlab' and isinstance(f,ast.Name) and f.id==program.array:
                index(node,node.args[0]);return
            if isinstance(f,ast.Attribute):
                need(lang=='python' and isinstance(f.value,ast.Name) and f.value.id in program.modules
                     and f.attr in FUNCS,'unknown qualified function')
                replace(f,f.attr)
            else:
                need(isinstance(f,ast.Name) and f.id in FUNCS,'unsupported function')
            visit(node.args[0])
        elif isinstance(node,ast.Name):
            if program.wrapped and node.id==('t' if lang!='python' else program.arguments[0]):
                raise ValueError('nonautonomous time reference')
            need(node.id in params or (not indexed and node.id in names),
                 'undeclared or ambiguous scalar: '+node.id)
        elif isinstance(node,ast.Constant):
            need(type(node.value) in (int,float),'numeric constants required')
            Q(ast.get_source_segment(raw,node))
        elif isinstance(node,ast.UnaryOp) and isinstance(node.op,(ast.UAdd,ast.USub)):
            visit(node.operand)
        elif isinstance(node,ast.BinOp) and isinstance(node.op,(ast.Add,ast.Sub,ast.Mult,ast.Div,ast.Pow)):
            visit(node.left);visit(node.right)
        else:raise ValueError('unsupported scalar expression')
    visit(tree.body)
    for start,end,value in sorted(replacements,reverse=True):
        raw=raw[:start]+value+raw[end:]
    return raw if lang=='python' else raw.replace('**','^')


def _python(text):
    module=ast.parse(text)
    imports=[]; funcs=[]
    for stmt in module.body:
        if isinstance(stmt,ast.Import):
            for alias in stmt.names:
                need((alias.name,alias.asname) in (('numpy','np'),('numpy',None),('math',None)),
                     'unsupported import or alias')
                imports.append(alias.asname or alias.name)
        elif isinstance(stmt,ast.ImportFrom):
            need(not stmt.level and stmt.module in ('numpy','math') and
                 all(a.name in FUNCS and not a.asname for a in stmt.names),'unsupported import')
        elif isinstance(stmt,ast.FunctionDef):funcs.append(stmt)
        elif not (isinstance(stmt,ast.Expr) and isinstance(stmt.value,ast.Constant)
                  and isinstance(stmt.value.value,str)):
            raise ValueError('expected only imports and a single function')
    need(len(funcs)==1,'single derivative function required')
    f=funcs[0];a=f.args
    args=tuple(x.arg for x in a.args)
    blocked={'np','math','numpy'}|FUNCS
    need(not f.decorator_list and not f.returns and not any(x.annotation for x in a.args)
         and not getattr(f,'type_params',[]) and len(args)>=2 and len(set(args))==len(args)
         and not (a.defaults or a.vararg or a.kwonlyargs or a.posonlyargs or a.kwarg)
         and not blocked.intersection(args) and f.name not in blocked,'unsupported function binding')
    labels=();const=[]
    for st in f.body[:-1]:
        need(type(st)==ast.Assign and len(st.targets)==1,'only literal parameters or state unpacking')
        target=st.targets[0]
        if isinstance(target,(ast.Tuple,ast.List)):
            need(target.elts and not labels and isinstance(st.value,ast.Name) and st.value.id==args[1]
                 and all(isinstance(el,ast.Name) and el.id not in blocked for el in target.elts),
                 'invalid state unpacking')
            labels=tuple(el.id for el in target.elts)
        else:
            need(isinstance(target,ast.Name) and target.id not in blocked,'invalid constant')
            const.append((target.id,str(Q(ast.get_source_segment(text,st.value))),st.lineno))
    need(isinstance(f.body[-1],ast.Return),'terminal return required')
    v=f.body[-1].value
    if isinstance(v,ast.Call):
        need(isinstance(v.func,ast.Attribute) and isinstance(v.func.value,ast.Name)
             and v.func.value.id in imports,'array constructor requires an explicit import')
        need(ast.unparse(v.func) in ('np.array','numpy.array') and len(v.args)==1
             and not v.keywords,'array return only')
        v=v.args[0]
    need(isinstance(v,(ast.Tuple,ast.List)) and v.elts,'explicit return vector required')
    entries=tuple(Output(j,'return['+str(j)+']',ast.get_source_segment(text,e),e.lineno)
                  for j,e in enumerate(v.elts))
    return Program('python',Form.RETURN,entries,tuple(const),labels,args[1],True,args,tuple(imports))


def _block(lang,text,names=None):
    """Parse the complete statement sequence before resolving a single name."""
    comment='%' if lang=='matlab' else '#'
    body=[(i,line.split(comment,1)[0].strip()) for i,line in enumerate(text.splitlines(),1)]
    body=[(i,line) for i,line in body if line]
    need(body,'empty program')
    wrapped=lang in HEADER and bool(re.fullmatch(HEADER[lang],body[0][1]))
    if wrapped:
        end='}' if lang=='r' else 'end'
        need(body[-1][1]==end,'Incomplete function. Supply the explicit closing end or brace.')
        body=body[1:-1]
        if lang=='julia' and body and body[-1][1]=='nothing':body.pop()
        need(body,'empty wrapper')
    constants=[];outputs=[];labels=[]
    form=None
    def emit(kind,target,values,line,slot=0):
        nonlocal form
        need(form is None or (kind==form and kind in (Form.MUTATE,Form.NAMED)),
             'mixed or repeated output conventions')
        form=kind
        for j,expr in enumerate(values):
            need(expr.strip(),'empty coordinate')
            outputs.append(Output(slot+j,target,expr.strip(),line))
    for pos,(i,line) in enumerate(body):
        if line.endswith(';'):line=line[:-1].strip()
        if lang=='r':
            ret=re.fullmatch(r'list\s*\(\s*c\s*\((.+)\)\s*\)',line)
            if ret:
                need(pos==len(body)-1,'discarded R value: list(c(...)) must be terminal')
                emit(Form.LIST,'list(c(...))',ret[1].split(','),i)
                continue
        match=re.fullmatch(r'([^=]+?)\s*'+(r'(?:<-|=)' if lang=='r' else '=')+r'\s*(.+)',line)
        need(match,'expected one scalar assignment at line '+str(i))
        left,right=match[1].strip(),match[2].strip()
        if lang=='matlab' and left=='dydt':
            need(form is None,'mixed or repeated output conventions')
            rows=column(right)
            offset=text.splitlines()[i-1].index('[')
            form=Form.COLUMN
            for j,row in enumerate(rows):
                outputs.append(Output(j,left,row.expression,i,(offset+row.start,offset+row.end)))
            continue
        if lang in TARGET:
            delimiters=r'\(\s*([0-9]+)\s*\)' if lang=='matlab' else r'\[\s*([0-9]+)\s*\]'
            idx=re.fullmatch(TARGET[lang]+r'\s*'+delimiters,left)
            if idx:
                need(not (wrapped and lang=='r'),'R wrapper must return a terminal list')
                emit(Form.MUTATE,left,[right],i,int(idx[1])-1)
                continue
        need(re.fullmatch(IDENT,left) and left!=TARGET.get(lang),'invalid assignment target')
        if left.startswith('d') and len(left)>1 and (names is None or left[1:] in names):
            need(not wrapped,'local variable cannot write a derivative output')
            emit(Form.NAMED,left,[right],i,len(labels))
            labels.append(left[1:])
        else:
            need(not outputs,'only literal parameters before output assignments')
            constants.append((left,str(Q(right)),i))
    need(outputs and {o.slot for o in outputs}==set(range(len(outputs))),
         'missing, duplicate or invalid output slot')
    need(len(set(labels))==len(labels),'duplicate named derivative')
    if wrapped:
        valid={'julia':(Form.MUTATE,),'matlab':(Form.MUTATE,Form.COLUMN),'r':(Form.LIST,)}
        need(form in valid[lang],'missing declared output')
    return Program(lang,form,tuple(outputs),tuple(constants),tuple(labels),
                   ARRAY.get(lang,'') if form!=Form.NAMED else '',wrapped)


def parse(lang,text,names=None):
    need(lang in LANGUAGES and isinstance(text,str) and 0<len(text)<=150000,'invalid source')
    check_source(text,lang)
    try:
        if lang=='python' and re.search(r'(?m)^\s*(?:def\b|from\b|import\b|@)',text):
            return confirm_outputs(text,_python(text))
        return confirm_outputs(text,_block(lang,text,names))
    except (SyntaxError,RecursionError) as e:
        raise ValueError('unsupported program syntax') from e


def discover(lang,text):
    """Discovery never rewrites a function into an unscoped derivative block."""
    program=parse(lang,text)
    need(len(program.outputs)<=32,'too many coordinates')
    labels=list(program.labels)
    if program.wrapped or program.form in (Form.MUTATE,Form.COLUMN,Form.LIST):
        # Placeholders are internal to this shape check, never proposed as user names.
        placeholders=['slot'+str(i) for i in range(len(program.outputs))]
        if program.wrapped or program.form!=Form.LIST or '[' in text:
            values={k:'1' for k in program.arguments[2:]}
            program.bind(labels or placeholders,values)
    return labels,program
