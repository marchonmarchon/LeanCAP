"""Revision-bound worksheet snapshots. A digest gives identity only."""
import json, hashlib, re, ast, keyword
from fractions import Fraction as F
from datetime import datetime,timezone

def wire(x):
    return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def digest(b):
    return hashlib.sha256(b).hexdigest()

class Snapshot(dict):
    """Keep dict compatibility, reject mutated values at every review boundary."""
    def __init__(self,data):
        super().__init__(data)
        self._original=wire(data)
        self.captured=datetime.now(timezone.utc).isoformat()

import weakref
_live={}
def _capture(data):
    obj=Snapshot(data)
    key=id(obj)
    def discard(ref):
        if _live.get(key,(None,))[0] is ref:_live.pop(key,None)
    _live[key]=(weakref.ref(obj,discard),obj._original)
    return obj

def read(obj):
    ref,original=_live.get(id(obj),(None,None))
    if ref is None or ref() is not obj or original!=obj._original:
        raise ValueError('Reconstructed record is display-only. Recapture the source.')
    if type(obj)!=Snapshot or wire(obj)!=obj._original:
        raise ValueError('Changed or historical worksheet. Recapture the original inputs.')
    return json.loads(obj._original)

def number(q):
    q=F(q)
    return ['c',str(q.numerator),str(q.denominator)]

def operator(op,a,b):
    if op=='-' and b[0]=='c':return ['+',a,number(-F(int(b[1]),int(b[2])))]
    if op=='-' :return ['+',a,['*',b,number(-1)]]
    return [op,a,b]

def parse(expr,env):
    """Preserve operators, including division by constants, before normalization."""
    src=expr.strip().replace('^','**')
    def node(t):
        if isinstance(t,ast.Name):return env[t.id]
        if isinstance(t,ast.Constant):return number(ast.get_source_segment(src,t))
        if isinstance(t,ast.UnaryOp):
            a=node(t.operand)
            if isinstance(t.op,ast.UAdd):return a
            if a[0]=='c':return number(-F(int(a[1]),int(a[2])))
            return ['*',a,number(-1)]
        if isinstance(t,ast.Call):return [t.func.id,node(t.args[0])]
        return operator({ast.Add:'+',ast.Sub:'-',ast.Mult:'*',ast.Div:'/',ast.Pow:'^'}[type(t.op)],node(t.left),node(t.right))
    return node(ast.parse(src,mode='eval').body)

def record(data):
    names=data['state_order']
    params=data['parameters']
    env={k:['state',str(i+1)] for i,k in enumerate(names)}
    env.update({k:number(v) for k,v in params.items()})
    equations=[]
    for i,(name,text) in enumerate(zip(names,data['expressions'],strict=True)):
        origin=data.get('locations',{}).get(name,'system['+str(i)+']')
        equations.append(dict(owner=env[name],name=name,source=origin,expression=text,
                             tree=parse(text,env),slot=i,core_index=i+1))
    data['declarations']=[dict(role='state',name=k,identity=env[k],position=i) for i,k in enumerate(names)]
    data['declarations']+=[dict(role='parameter',name=k,identity=['parameter',k],value=env[k]) for k in sorted(params)]
    if 'point' in data:data['exact_point']=[number(q) for q in data['point']]
    data.update(schema='leandog.untrusted-proposal/2',equations=equations,
                reader_version='3.0.0rc1',runtime_verified=False,translation_verified=False,
                paper_verified=False,arithmetic='Exact real interpretation. Runtime behavior unchecked.',
                parameter_values={k:env[k] for k in params})
    from .native import screen
    data['syntax_check'],data['reader_blocks']=screen(data)
    data['revision']=digest(wire(data))
    return _capture(data)

def sympy_record(system,variables,equilibrium,parameters):
    import sympy as s
    for kind,seq in [('system',system),('variables',variables),('equilibrium',equilibrium)]:
        if type(seq) not in (list,tuple):
            raise TypeError(kind+' requires an ordered scalar list or tuple in state order')
    xs=list(variables)
    if not 1<=len(xs)<=32 or len(system)!=len(xs) or len(equilibrium)!=len(xs):
        raise ValueError('Require one equation and coordinate per state (1–32)')
    if parameters is None:parameters={}
    if type(parameters) not in (dict,list,tuple):raise TypeError('Use a plain dict or explicit parameter pairs')
    pairs=list(parameters.items()) if type(parameters)==dict else parameters
    if any(type(p) not in (tuple,list) or len(p)!=2 for p in pairs):raise ValueError('Invalid parameter pairs')
    symbols=xs+[p[0] for p in pairs]
    if any(type(v)!=s.Symbol or not re.fullmatch('[A-Za-z][A-Za-z0-9_]*',v.name)
           or keyword.iskeyword(v.name) or v.name in {'exp','sin','cos','log','t','True','False','I','E','pi','oo','nan','zoo'}
           or v.is_real is False or v.is_commutative is not True for v in symbols):
        raise ValueError('Use distinct unambiguous real identifiers')
    if len({v.name for v in symbols})!=len(symbols):raise ValueError('Duplicate state or parameter')
    def rat(q):
        if type(q) in (int,F) or isinstance(q,s.Rational):return s.Rational(q)
        raise TypeError('Use exact rational scalars')
    point=[rat(v) for v in equilibrium]
    ps={k:rat(v) for k,v in pairs}
    for k,v in zip(symbols,point+list(ps.values())):
        for prop,truth in k._assumptions_orig.items():
            if prop not in {'real','commutative','positive','negative','zero','integer','even','odd',
                            'nonnegative','nonpositive','rational','prime','composite','nonzero','finite'}:
                raise ValueError('Unsupported assumption '+prop)
            if getattr(v,'is_'+prop) is not truth:raise ValueError('Contradictory assumption '+prop)
    terms=[rat(t) if type(t)==int else t for t in system]
    for t in terms:
        if not isinstance(t,s.Expr) or not t.free_symbols<=set(symbols) or any(
            not (isinstance(u,s.Rational) or type(u) in (s.Symbol,s.Mul,s.Add,s.Pow))
            or (type(u)==s.Pow and (not isinstance(u.exp,s.Integer) or not 0<=u.exp<=24))
            for u in s.preorder_traversal(t)):
            raise ValueError('Require explicit polynomial objects before substitution. Check division, powers and floats.')
    polys=[s.Poly(t.xreplace(ps),*xs,domain=s.QQ).as_expr() for t in terms]
    residual=[str(t.xreplace(dict(zip(xs,point)))) for t in polys]
    return record(dict(review='required',language='sympy',state_order=list(map(str,xs)),
        point=list(map(str,point)),symbols=list(map(s.srepr,symbols)),residuals=residual,
        equilibrium_status='zero residual' if set(residual)=={'0'} else 'nonzero residual',
        parameters={str(k):str(v) for k,v in ps.items()},expressions=list(map(str,polys)),
        supplied=list(map(s.srepr,terms)),guards=[],domain_history='unknown before object construction',
        units='unknown',notice='Supplied objects only. Prior domain restrictions, overwritten keys and rational construction history are unknown. Runtime unchecked.'))
