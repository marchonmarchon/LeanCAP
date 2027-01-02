"""Resolve the supported indexed languages before parsing mathematical expressions."""
import ast,re
from math3 import need

# Neither user state names nor parameters may start with an underscore.
_SLOT = '_ld_state_'
def check_source(text,lang):
    need(not re.search(r'\r(?!\n)',text),'ambiguous lone CR requires original source review')
    need(text.isascii(),'non-ASCII identifiers or characters need manual transcription')
    need(_SLOT not in text and not re.search(r'[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]',text),'reserved token or unsupported control character')
    if lang=='julia':
        need('#=' not in text and '=#' not in text,'Julia block comments require manual translation')
    if lang=='matlab':
        need('%{' not in text and '%}' not in text and '...' not in text,'MATLAB block comments and continuations require manual translation')
    if lang in ('latex','matlab','exact'):
        need('#' not in text,'unsupported comment syntax')

def check_math_names(eq,names,params):
    allowed=set(params)|set(names)|{'exp','sin','cos','log'}
    for s in eq.values():
        for t in ast.walk(ast.parse(s.strip().replace('^','**'),mode='eval')):
            if isinstance(t,ast.Name):need(t.id in allowed,'unknown scalar '+t.id)
    return 'named'

def cancellation(rows,names,params):
    """Probe the small, integral affine subset without evaluating input code."""
    from fractions import Fraction
    trees=[ast.parse(s.strip(),mode='eval').body for s in rows]
    def calc(node,env):
        if isinstance(node,ast.Name):return env[node.id]
        if isinstance(node,ast.Constant):return node.value
        if isinstance(node,ast.UnaryOp):
            a=calc(node.operand,env)
            if isinstance(node.op,ast.USub):return -a
            if isinstance(node.op,ast.UAdd):return a
        if isinstance(node,ast.BinOp):
            a,b=calc(node.left,env),calc(node.right,env)
            if isinstance(node.op,ast.Add):return a+b
            if isinstance(node.op,ast.Sub):return a-b
            if isinstance(node.op,ast.Mult):return a*b
        raise ValueError('outside probe subset')
    try:
        base={k:int(v) for k,v in params.items()}
        for shift in (0,30,60):
            for sign in (-1,1):
                env={k:Fraction(sign,2**shift) for k in names}
                native={k:float(v) for k,v in env.items()}
                for tree in trees:
                    if calc(tree,base|native)!=calc(tree,base|env):return True
        for focus in names:
            for shift in (30,60):
                for sign in (-1,1):
                    env={k:Fraction(sign,2**shift) if k==focus else Fraction(1) for k in names}
                    native={k:float(v) for k,v in env.items()}
                    for tree in trees:
                        exact=calc(tree,base|env)
                        observed=calc(tree,base|native)
                        if abs(Fraction(observed)-exact)*10**10>abs(exact):return True
        return False
    except (ArithmeticError,ValueError,KeyError,TypeError,RecursionError):return True

def has_offset(expr,names):
    def has_state(t):
        return any(isinstance(u,ast.Name) and u.id in names for u in ast.walk(t))
    return any(isinstance(t,ast.BinOp) and isinstance(t.op,(ast.Add,ast.Sub))
               and has_state(t.left)!=has_state(t.right)
               for t in ast.walk(ast.parse(expr.strip(),mode='eval')))

def polynomial_source(spec,states):
    from ingest3 import source
    result=source(spec,states)
    need(not any('binary64' in v for v in result[0]['runtime_risks']),
         'possible cancellation, inspect in Science')
    return result

# These are lexical restrictions on the program input, not on abstract state labels.
import keyword
_RESERVED={
 'python':set(keyword.kwlist),
 'julia':set('true false nothing missing Inf Inf16 Inf32 Inf64 NaN NaN16 NaN32 NaN64 pi im begin while if for try return break continue function macro quote let local global const do struct module baremodule using import export end else elseif catch finally where in isa abstract primitive mutable public'.split()),
 'r':set('F T TRUE FALSE NA Inf NaN NULL NA_integer_ NA_real_ NA_complex_ NA_character_ if else repeat while function for in next break'.split()),
 'matlab':set('true false NaN Inf nan inf pi eps i j end break case catch classdef continue else elseif for function global if otherwise parfor persistent return spmd switch try while'.split())
}
def check_names(lang,names):
    bad=set(names)&_RESERVED.get(lang,set())
    need(not bad,'reserved program name: '+', '.join(sorted(bad)))

# Match derivative notation only in the assignment target. Never turn a
# derivative on the right into a possible scalar identifier.
_DOT=r'\\dot\{([A-Za-z]\w*)\}'
_RATE=r'\\frac\{d([A-Za-z]\w*)\}\{dt\}'
def tex_assignment(line):
    lhs,sep,rhs=line.partition('=')
    if not sep:return line
    m=re.fullmatch(_DOT+'|'+_RATE,lhs.strip())
    if m:lhs='d'+(m[1] or m[2])
    check_tex_rhs(rhs)
    return lhs+sep+rhs

def check_tex_rhs(rhs):
    need(not re.search(r"\\(?:d+dot|dot|partial)|\\(?:d|t)?frac\s*\{\s*d\s*[A-Za-z]\w*\s*\}\s*\{\s*d\s*t\s*\}|['′]|\bd[A-Za-z]\w*\s*/\s*dt\b",rhs),
         'implicit or nested derivative on the right, supply an explicit ODE')
