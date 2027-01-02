"""Restricted scalar grammars. Read original tokens before any replacement.
No fallback to a different language on failure. All spans are half-open.
"""
from dataclasses import dataclass
import ast
import re
from math3 import need,Q

_TOKEN=re.compile(r'[A-Za-z][A-Za-z0-9_]*|[0-9]+(?:\.[0-9]+)?|\.[*/^]|\*\*|[][.()+*/^,;-]')
@dataclass(frozen=True)
class Token:
    text:str
    start:int
    end:int

def lex(text):
    pos=0
    while pos<len(text):
        if text[pos] in ' \t':
            pos+=1
            continue
        m=_TOKEN.match(text,pos)
        need(m is not None,'unsupported token at column '+str(pos+1))
        yield Token(m[0],pos,m.end())
        pos=m.end()

@dataclass(frozen=True)
class Row:
    expression:str
    start:int
    end:int

def column(raw):
    """A semicolon-delimited column only. Detect concatenation before parsing scalars."""
    need(raw.startswith('[') and raw.endswith(']'),'expected MATLAB column vector')
    tokens=list(lex(raw[1:-1]))
    rows=[]
    depth=0
    prev=first=None
    for t in tokens+[Token(';',len(raw)-2,len(raw)-2)]:
        op=t.text
        need(op not in ('[',']',','),'nested array or multiple MATLAB columns')
        if op==';':
            need(depth==0 and prev is not None,'missing MATLAB row or unbalanced group')
            rows.append(Row(raw[first+1:prev.end+1],first+1,prev.end+1))
            prev=first=None
            continue
        if first is None:first=t.start
        if prev and not depth and prev.end<t.start:
            # At array level a gap can begin another element, even before '('.
            ends=prev.text==')' or prev.text[0].isalnum()
            begins=op=='(' or op[0].isalnum()
            signed=op in ('+','-') and raw[t.end+1:t.end+2] not in (' ','\t')
            need(not (ends and (begins or signed)), 'ambiguous MATLAB array columns')
        depth+=(op=='(')-(op==')')
        need(depth>=0,'unbalanced MATLAB expression')
        prev=t
    # Second pass on source characters, independent of tokenization and row construction.
    check_column(raw,rows)
    return rows

def check_column(raw,rows):
    depth=0
    bounds=[]
    start=1
    for i in range(1,len(raw)):
        ch=raw[i]
        if ch in ' \t' and depth==0:
            l=raw[:i].rstrip();r=raw[i:].lstrip()
            if l and r and (l[-1].isalnum() or l[-1] in '_)'):
                need(not (r[0].isalnum() or r[0] in '_(' or
                          (r[0] in '+-' and len(r)>1 and not r[1].isspace())),
                     'independent shape check found another column')
        if ch in ';]':
            need(depth==0 and (ch==';' or i==len(raw)-1),'malformed column')
            part=raw[start:i];bounds.append((start+len(part)-len(part.lstrip()),start+len(part.rstrip())))
            start=i+1
        depth+=(ch=='(')-(ch==')')
        need(depth>=0,'unbalanced group')
    need(bounds==[(r.start,r.end) for r in rows] and all(raw[r.start:r.end]==r.expression for r in rows),
         'independent output span disagreement')

@dataclass(frozen=True)
class Scalar:
    kind:str
    value:str
    children:tuple=()
    def text(self):
        if self.kind in ('number','state','parameter'):return self.value
        if self.kind=='function':return self.value+'('+self.children[0].text()+')'
        if self.kind=='unary':return '('+self.value+self.children[0].text()+')'
        return '('+self.children[0].text()+self.value+self.children[1].text()+')'

# Precedence climbing over a small intersection with explicit language profiles.
# Index reads are the only allowed vector operations. No evaluation or imports.
def scalar(raw,lang,array,indexed,names,params,modules):
    ts=list(lex(raw));pos=0
    need(0<len(ts)<=512,'scalar token budget exceeded')
    def peek():return ts[pos].text if pos<len(ts) else ''
    def take(expected=None):
        nonlocal pos
        v=peek()
        need(v and (expected is None or v==expected),'unexpected token in '+lang+' expression')
        pos+=1
        return v
    ops={'+':10,'-':10,'*':20,'/':20,('**' if lang=='python' else '^'):40}
    if lang=='matlab':ops.update({'.*':20,'./':20,'.^':40})
    def expr(minimum=0,depth=0):
        need(depth<64,'expression depth requires manual review')
        v=take()
        if v in ('+','-'):a=Scalar('unary',v,(expr(30,depth+1),))
        elif v=='(':
            a=expr(0,depth+1);take(')')
        elif v[0].isdigit():
            Q(v);a=Scalar('number',v)
        elif indexed and v==array:
            left,right=('(',')') if lang=='matlab' else ('[',']')
            take(left);n=take();take(right)
            need(n.isdigit() and len(n)<=3,'literal state index required')
            slot=int(n)-(lang!='python')
            need(0<=slot<len(names),'state index outside declared vector')
            a=Scalar('state',names[slot])
        elif v in params:a=Scalar('parameter',v)
        elif not indexed and v in names:a=Scalar('state',v)
        else:
            if lang=='python' and v in modules:
                take('.');v=take()
            need(v in ('exp','sin','cos','log'),'unresolved scalar binding '+v)
            take('(');arg=expr(0,depth+1);take(')')
            a=Scalar('function',v,(arg,))
        while peek() in ops and ops[peek()]>=minimum:
            op=take();prec=ops[op]
            rhs=expr(prec+(prec!=40 or lang=='matlab'),depth+1)
            a=Scalar('binary','**' if prec==40 else op.lstrip('.'),(a,rhs))
        return a
    result=expr()
    need(pos==len(ts),'unexpected trailing scalar tokens')
    return result

def validate(raw,lang,array,indexed,names,params,modules,other):
    """Compare binding and operator trees before simplification, including exact decimals."""
    def fingerprint(text):
        text=text.replace('^','**')
        t=ast.parse(text,mode='eval')
        for n in ast.walk(t):
            if isinstance(n,ast.Constant):
                n.value=str(Q(ast.get_source_segment(text,n)))
        return ast.dump(t,include_attributes=False)
    try:
        tree=scalar(raw,lang,array,indexed,names,params,modules)
        rendered=tree.text()
        need(fingerprint(rendered)==fingerprint(other),'independent scalar translation disagreement')
        # Preserve original spelling after agreeing on every operator and state index.
        return other
    except (SyntaxError,RecursionError) as exc:
        raise ValueError('scalar structure requires review') from exc

def confirm_outputs(source,program):
    """Cross-check target ownership from the original text, before name binding."""
    lang=program.lang
    form=program.form.name
    lines=source.splitlines()
    out=program.outputs
    if form=='COLUMN':
        line=lines[out[0].line-1].partition('%')[0]
        begin=line.index('[')
        raw=line[begin:line.rindex(']')+1]
        check_column(raw,[Row(o.expr,o.span[0]-begin,o.span[1]-begin) for o in out])
    elif form=='RETURN':
        # Python's native AST defines list/tuple arity. Recheck constructor
        # dependencies and require imported primitives for wrapped functions.
        module=ast.parse(source)
        bound={a.name for stmt in module.body if isinstance(stmt,ast.ImportFrom) for a in stmt.names}
        ret=[s for s in ast.walk(module) if isinstance(s,ast.Return)]
        need(len(ret)==1,'expected exactly one Python return')
        v=ret[0].value
        if isinstance(v,ast.Call):v=v.args[0]
        need(len(v.elts)==len(out),'Python result width disagreement')
        for call in ast.walk(v):
            if isinstance(call,ast.Call) and isinstance(call.func,ast.Name):
                need(call.func.id in bound,'unbound Python function')
    elif form=='LIST':
        line=lines[out[0].line-1].partition('#')[0]
        depth=0;count=1
        for ch in line:
            if ch=='(':depth+=1
            if ch==')':depth-=1
            if ch==',':
                need(depth==2,'nested R result or non-scalar argument')
                count+=1
            need(depth>=0,'unbalanced R list')
        need(depth==0 and count==len(out),'R result width disagreement')
    elif form=='MUTATE':
        left,right=('(',')') if lang=='matlab' else ('[',']')
        array={'matlab':'dydt','julia':'du','r':'dstate'}[lang]
        observed=[]
        for line in lines:
            lhs=line.partition('%' if lang=='matlab' else '#')[0].strip()
            if not lhs.startswith(array):continue
            rest=lhs[len(array):].lstrip()
            if not rest.startswith(left):continue
            n,end,_=rest[1:].partition(right)
            need(end and n.strip().isdigit(),'nonliteral output coordinate')
            observed.append(int(n)-1)
        need(observed==[o.slot for o in out] and sorted(observed)==list(range(len(out))),
             'write coverage disagreement')
    elif form=='NAMED':
        for o in out:
            label=lines[o.line-1].split('=')[0].split('<-')[0].strip()
            need(label=='d'+program.labels[o.slot],'named scalar ownership disagreement')
    else:
        raise ValueError('unknown output convention')
    return program
