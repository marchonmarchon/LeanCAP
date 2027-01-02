"""Restricted static source review. Only explicit, user-declared profiles enter here."""
import ast, json, keyword, re
from fractions import Fraction as Q
from .record import digest,wire,record,_capture
from .backward import reconstruct
from .matrices import matrix_capture, dependencies

def require(ok,msg,node=None):
    if not ok:raise ValueError((f'Line {node.lineno}: ' if node is not None else '')+msg)

def inspect_source(raw,language):
    require(type(raw)==bytes and 0<len(raw)<=150000,'Supply 1–150000 original bytes')
    s=raw.decode('utf8')
    result=dict(source_sha256=digest(raw),kind='unknown',review='unverified',translation_verified=False)
    if language=='matlab' and re.search(r'(?m)^\s*A\d*\s*=',s):
        return dict(result,kind='matrix',missing=dependencies(s),action='Check parameters and timebase. MATLAB is inspection only. Supply an independently checked matrix export.')
    if language=='python':
        try:body=ast.parse(s).body
        except SyntaxError as e:raise ValueError(f'Python syntax at line {e.lineno}: {e.msg}') from e
        if body and isinstance(body[0],ast.ImportFrom):body=body[1:]
        if len(body)==1 and isinstance(body[0],ast.ClassDef):body=body[0].body
        funcs=[n for n in body if isinstance(n,ast.FunctionDef)]
        if funcs:
            return dict(result,kind='field',functions=[dict(name=f.name,line=f.lineno,
                decorators=list(map(ast.unparse,f.decorator_list)),arguments=[x.arg for x in f.args.args]) for f in funcs],
                action='Confirm argument convention, ordered states and parameter bindings. Supply one function or a single-method class.')
        if any(isinstance(st,ast.Assign) and any(isinstance(t,ast.Name) and re.fullmatch(r'[Aa]\d*',t.id) for t in st.targets) for st in body):
            return dict(result,kind='matrix',action='Confirm state order, timebase and matrix role. Only literal numeric arrays are eligible.')
    return dict(result,action='Use the original restricted worksheet reader or provide a supported excerpt.')

def rational(v):
    require(type(v) in (str,int) and len(str(v))<=64 and re.fullmatch(r'[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:/[1-9][0-9]*)?',str(v)),'Use a bounded decimal, integer or exact fraction string')
    return str(Q(v))

def literal(n,src):
    if isinstance(n,ast.UnaryOp) and isinstance(n.op,(ast.USub,ast.UAdd)):
        return str((-1 if isinstance(n.op,ast.USub) else 1)*Q(literal(n.operand,src)))
    require(isinstance(n,ast.Constant) and type(n.value) in (int,float),'Expected a numeric literal',n)
    return rational(ast.get_source_segment(src,n))

def function(tree,ctx):
    body=tree.body
    if body and isinstance(body[0],ast.ImportFrom):
        require(ast.unparse(body[0])=='from dysts.base import staticjit' and ctx.get('decorator')=='staticjit','Unresolved decorator import')
        body=body[1:]
    if len(body)>1:
        require('function' in ctx,'Select a qualified function')
        choices={}
        for obj in body:
            if isinstance(obj,ast.ClassDef):
                require(not (obj.bases or obj.keywords or obj.decorator_list or obj.type_params) and len(obj.body)==1,'Only plain single-method classes')
                fn=obj.body[0]
            else:fn=obj
            require(isinstance(fn,ast.FunctionDef) and obj.name not in choices and obj.name not in ('staticjit','staticmethod'),'Module rebinding or executable statement',obj)
            require(not fn.returns and not fn.type_params and not (fn.args.vararg or fn.args.kwarg or fn.args.kwonlyargs) and all(not q.annotation for q in fn.args.args+fn.args.posonlyargs),'Unsupported module signature',fn)
            require(all(isinstance(q,ast.Name) and q.id in ('staticmethod','staticjit') for q in fn.decorator_list),'Unknown decorator',fn)
            require(all(isinstance(q,ast.Constant) for q in fn.args.defaults),'Nonliteral module default',fn)
            choices[obj.name]=obj
        key=ctx['function']
        require(type(key)==str and key.split('.')[0] in choices,'No matching function')
        body=[choices[key.split('.')[0]]]
    member=len(body)==1 and isinstance(body[0],ast.ClassDef)
    if member:
        cls=body[0]
        require(not (cls.bases or cls.decorator_list or cls.keywords or cls.type_params),'Use an isolated method without inherited or decorated class context',cls)
        body=cls.body
    require(len(body)==1 and isinstance(body[0],ast.FunctionDef),'Select exactly one function. Module-level bindings and overrides are unsupported.')
    f=body[0];a=f.args
    require(not (a.posonlyargs or a.vararg or a.kwarg or a.kwonlyargs or f.returns or f.type_params or any(x.annotation for x in a.args)),'Unsupported annotated or variable signature',f)
    decorators=[ast.unparse(t) for t in f.decorator_list]
    require(not member or decorators,'Class method requires explicit static binding',f)
    require(not decorators or (ctx['profile']=='dysts' and decorators in (['staticmethod'],['staticjit']) and ctx.get('decorator')==decorators[0]),'Confirm the exact decorator for a dysts body. Unknown or multiple decorators withheld.',f)
    require(decorators or 'decorator' not in ctx,'Declared decorator absent',f)
    require(isinstance(f.body[-1],ast.Return) and isinstance(f.body[-1].value,(ast.List,ast.Tuple)),'Expected a terminal list or tuple',f)
    return f

def capture(raw,lang,names,context):
    require(type(context)==dict and all(type(k)==str for k in context),'Use a context object')
    require(len(wire(context))<=32768,'Context size limit')
    ctx=json.loads(wire(context))
    require('locator' not in ctx or (type(ctx['locator'])==str and ctx['locator'].strip()),'Supply a nonempty locator')
    require(context==ctx,'Context must contain JSON values')
    meta=inspect_source(raw,lang)
    require(type(names) in (list,tuple) and 1<=len(names)<=10 and all(type(x)==str and re.fullmatch('[A-Za-z][A-Za-z0-9_]*',x) and not keyword.iskeyword(x) for x in names) and len(set(names))==len(names),'Supply distinct ordered state names (1–10)')
    names=list(names);src=raw.decode('ascii')
    require(not re.search(r'\r(?!\n)|\x00',src) and not re.search('coding[=:]','\n'.join(src.splitlines()[:2])),'Unsupported line endings or source encoding')
    require(lang=='python','Native program association unavailable for this language under this profile')
    context_checks(ctx,names)
    if ctx.get('profile')=='matrix':return matrix_capture(src,names,ctx,meta)
    require(set(ctx)<={'profile','parameters','decorator','locator','point','units','parameter_json','parameter_sha256','function'} and ctx.get('profile') in ('time-first','state-first','dysts'),'Select time-first, state-first or dysts and check context keys')
    require(len(src)<=32768,'Function exceeds 32 KiB')
    tree=ast.parse(src);compile(tree,'<field>','exec')
    f=function(tree,ctx);a=f.args;args=[q.arg for q in a.args]
    require(not set(names).intersection({'t','time'}),'Reserve t and time for the independent variable')
    n=len(names);ret=f.body[-1].value.elts
    require(len(ret)==n,'Return length differs from state count',f.body[-1])
    env={};vector=None
    if ctx['profile']=='dysts':
        require(args[:n]==names and args[n:n+1]==['t'] and f.name=='_rhs','Expected _rhs(states in order, t, parameters)',f)
        env.update(zip(names,names));pars=args[n+1:]
        require(pars==sorted(pars),'Parameter order differs from dysts sorted-key convention')
    else:
        require(len(args)>=2,'Missing state or time argument',f)
        ti=int(ctx['profile']=='state-first');vector=args[1-ti]
        require(args[ti] in ('t','time') and vector not in ('t','time'),'Check time and vector argument positions',f)
        pars=args[2:]
    require(len(a.defaults)<=len(pars) and not set(pars).intersection(names),'Ambiguous parameters or state names')
    defaults=dict(zip(args[len(args)-len(a.defaults):],a.defaults))
    params=ctx.get('parameters',{})
    require(type(params)==dict and set(params)<=set(pars),'Unknown parameter or invalid object')
    if ctx['profile']=='dysts':
        require(set(params)==set(pars),'Confirm all dysts parameters explicitly, including method defaults. Missing '+', '.join(sorted(set(pars)-set(params))),f)
    values={};origin={}
    for p in pars:
        if p in params:
            v=params[p];origin[p]='declared'
            if isinstance(v,list):v=list(map(rational,v))
            else:v=rational(v)
        else:
            require(p in defaults,'Missing parameter '+p)
            q=defaults[p];origin[p]='default'
            v=[literal(t,src) for t in q.elts] if isinstance(q,(ast.List,ast.Tuple)) else literal(q,src)
        if p in defaults:
            q=defaults[p]
            if isinstance(q,(ast.List,ast.Tuple)):
                [literal(t,src) for t in q.elts]
                require(type(v)==list and len(v)==len(q.elts),'Parameter shape mismatch')
            else:literal(q,src);require(type(v)==str,'Parameter must be scalar')
        require(type(v)!=list or 0<len(v)<=32,'Parameter array length')
        values[p]=v
    trace=[];guards=[];ops={ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/',ast.Pow:'**'}
    def render(t):
        if isinstance(t,ast.Name):
            require(t.id in env or (t.id in values and type(values[t.id])==str),'Unbound, time-dependent or forward reference '+t.id,t)
            return env.get(t.id,t.id)
        if isinstance(t,ast.Subscript) and isinstance(t.value,ast.Name):
            k=t.value.id
            require(isinstance(t.slice,ast.Constant) and type(t.slice.value)==int,'Use a literal index',t)
            i=t.slice.value
            if k==vector:
                require(0<=i<n,'State index out of bounds',t);return names[i]
            require(type(values.get(k))==list and 0<=i<len(values[k]),'Unknown array or bad parameter index',t)
            return f'ParamSlot{pars.index(k)}v{i}'
        if isinstance(t,ast.Constant):
            literal(t,src);return ast.get_source_segment(src,t)
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,(ast.UAdd,ast.USub)):
            return '('+('+' if isinstance(t.op,ast.UAdd) else '-')+render(t.operand)+')'
        require(isinstance(t,ast.BinOp) and type(t.op) in ops,'Unsupported operation. Extract an independently justified Jacobian for transcendental fields.',t)
        if type(t.op)==ast.Pow:require(isinstance(t.right,ast.Constant) and type(t.right.value)==int and 0<=t.right.value<=24,'Use integer powers 0–24',t)
        if type(t.op)==ast.Div:guards.append(dict(line=t.lineno,expression=ast.get_source_segment(src,t.right),condition='nonzero'))
        val='('+render(t.left)+ops[type(t.op)]+render(t.right)+')'
        require(len(val)<=4096,'Expansion limit',t);return val
    require(not any(x.startswith('ParamSlot') for x in names+args),'Reserved internal symbol')
    for st in f.body[:-1]:
        require(isinstance(st,ast.Assign) and len(st.targets)==1,'Use single assignments without branching or mutation',st)
        dst=st.targets[0]
        if isinstance(dst,(ast.List,ast.Tuple)):
            require(vector and not env and isinstance(st.value,ast.Name) and st.value.id==vector and all(isinstance(q,ast.Name) for q in dst.elts) and [q.id for q in dst.elts]==names and not set(names).intersection(args),'Unpacking must match state order without shadowing',st)
            env.update(zip(names,names));continue
        require(isinstance(dst,ast.Name) and dst.id not in env and dst.id not in names+args and not dst.id.startswith('ParamSlot'),'Reassignment, mutation or shadowing',st)
        env[dst.id]=render(st.value)
        trace.append(dict(name=dst.id,line=st.lineno,source=ast.get_source_segment(src,st.value)))
    outputs=[render(t) for t in ret]
    unused=sorted(set(pars)-{q.id for q in ast.walk(f) if isinstance(q,ast.Name) and isinstance(q.ctx,ast.Load)})
    flat={}
    for p,v in values.items():
        if type(v)==list:flat.update({f'ParamSlot{pars.index(p)}v{i}':q for i,q in enumerate(v)})
        else:flat[p]=v
    data=dict(language=lang,source_text=src,source_sha256=digest(raw),profile_context=ctx,review='required',
        state_order=names,parameters=flat,original_parameters=values,parameter_origin=origin,guards=guards,
        domain_history='Original divisions retained',expressions=outputs,bindings=trace,unused_parameters=unused,source_kind='field',
        locations={name:f'line {t.lineno}, column {t.col_offset+1}' for name,t in zip(names,ret)},
        function=f.name,scope='Declared mathematical body only. Decorators and runtime behavior unverified.')
    cls=next(obj for obj in tree.body if obj is f or isinstance(obj,ast.ClassDef) and f in obj.body)
    qualified=(cls.name+'.' if type(cls)==ast.ClassDef else '')+f.name
    require(ctx.get('function',qualified)==qualified,'Wrong selected function')
    trees,agreement=reconstruct(raw,names,ctx)
    require(agreement==structure(f,src,qualified,defaults),'Source binding, expression or order disagreement')
    data.update(function=qualified,definition_line=f.lineno,syntax_agreement=digest(wire(agreement)),
                decorator_origin='static import only' if type(tree.body[0])==ast.ImportFrom else 'declared excerpt' if f.decorator_list else 'none')
    if 'point' in ctx:data['point']=ctx['point']
    w=record(data)
    require([q['tree'] for q in w['equations']]==trees,'Reverse source reconstruction disagrees')
    return w

def structure(f,src,qualified,defaults):
    """Compare names before two different parameters can collapse to one number."""
    def node(t):
        if isinstance(t,ast.Name):return ('name',t.id)
        if isinstance(t,ast.Constant):return ('c',literal(t,src))
        if isinstance(t,ast.Subscript):return ('index',t.value.id,t.slice.value)
        if isinstance(t,ast.UnaryOp):return ('u-' if type(t.op)==ast.USub else 'u+',node(t.operand))
        ops={ast.Pow:'**',ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/'}
        return (ops[type(t.op)],node(t.left),node(t.right))
    pairs=[]
    for st in f.body[:-1]:
        dst=st.targets[0]
        pairs.append(([dst.id] if isinstance(dst,ast.Name) else [v.id for v in dst.elts],node(st.value)))
    ds={k:([literal(e,src) for e in v.elts] if isinstance(v,(ast.Tuple,ast.List)) else literal(v,src)) for k,v in defaults.items()}
    return (qualified,ast.unparse(f.decorator_list[0]) if f.decorator_list else '',[a.arg for a in f.args.args],ds,pairs,[node(e) for e in f.body[-1].value.elts])

def context_checks(ctx,names):
    if 'point' in ctx:
        v=ctx['point']
        require(type(v)==list and len(v)==len(names) and all(type(x)==str and rational(x)==x for x in v),'Use one canonical rational string per coordinate')
    if 'units' in ctx:
        u=ctx['units']
        require(type(u)==dict and set(u)=={'time','states'} and u['time'] in ('s','ms','min','h','day') and type(u['states'])==dict and set(u['states'])==set(names) and all(type(x)==str and re.fullmatch('[A-Za-z0-9./^*-]{1,32}',x) for x in u['states'].values()),'Supply time and named state units')
    if {'parameter_json','parameter_sha256'}&ctx.keys():
        from .evidence import unique
        text=ctx.get('parameter_json')
        require(type(text)==str and digest(text.encode())==ctx.get('parameter_sha256'),'Parameter snapshot digest mismatch')
        p=json.loads(text,object_pairs_hook=unique)
        require(type(p)==dict and ('parameters' not in ctx or wire(ctx['parameters'])==wire(p)),'Conflicting parameter declarations')
        ctx['parameters']=p
