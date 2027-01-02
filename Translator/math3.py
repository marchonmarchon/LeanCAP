"""Untrusted exact expression checks extracted from LeanDog Beta 8."""
import ast, re, json, math, functools, sys
from fractions import Fraction as F
import sympy as S
from functools import lru_cache
VERSION='3.0.0-beta.8'
def need(ok,msg):
    if not ok: raise ValueError(msg)

def Q(x):
    need(type(x) in (str,int) and re.fullmatch(r'-?\d+(?:/\d+|\.\d+)?',str(x)), 'use quoted exact fractions or decimals')
    need(len(str(x))<=512 and ('/' not in str(x) or int(str(x).split('/')[1])!=0),'invalid rational')
    return S.Rational(str(x))

@lru_cache(8192)
def simp(e): return S.cancel(e)
@lru_cache(32768)
def deriv(e,x): return simp(e.diff(x))
@lru_cache(8192)
def parse_expr(src,names):
    need(type(src)==str and src.isascii() and '#' not in src and len(src)<=2048,'scalar expression required')
    src=src.strip().replace('^','**')
    symbols={n:S.Symbol(n,real=True) for n in names}
    guards=[]
    def walk(t):
        if isinstance(t,ast.Name) and t.id in symbols:return symbols[t.id]
        if isinstance(t,ast.Constant) and type(t.value) in (int,float):
            return Q(ast.get_source_segment(src,t))
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,(ast.USub,ast.UAdd)):
            a=walk(t.operand)
            return -a if isinstance(t.op,ast.USub) else a
        if isinstance(t,ast.Call):
            need(isinstance(t.func,ast.Name) and t.func.id in ('exp','sin','cos','log') and len(t.args)==1 and not t.keywords,'unsupported function')
            arg=walk(t.args[0])
            if t.func.id=='log':
                need(arg.is_positive is True,'log needs provably positive input')
            return getattr(S,t.func.id)(arg)
        need(isinstance(t,ast.BinOp),'unknown variable or unsupported syntax')
        a,b=walk(t.left),walk(t.right)
        if isinstance(t.op,ast.Add):return a+b
        if isinstance(t.op,ast.Sub):return a-b
        if isinstance(t.op,ast.Mult):return a*b
        if isinstance(t.op,ast.Div):
            need(b!=0,'zero denominator');guards.append(b);return a/b
        need(isinstance(t.op,ast.Pow) and b.is_Integer and abs(b)<=24,'integer powers up to 24')
        if b<0:
            need(a!=0,'zero denominator');guards.append(a)
        return a**b
    f=walk(ast.parse(src,mode='eval').body)
    return simp(f),tuple(guards)

def model(d):
    need(type(d["states"])==list and type(d["rhs"])==list,"expected arrays")
    names=tuple(d['states']);p=d.get('parameters',{})
    need(isinstance(p,dict) and names and len(set(names+tuple(p)))==len(names)+len(p),'distinct names')
    allnames=names+tuple(p)
    need(all(re.fullmatch('[A-Za-z][A-Za-z0-9_]*',n) for n in allnames),'invalid name')
    syms=[S.Symbol(n,real=True) for n in allnames]
    subs=dict(zip(syms[len(names):],map(Q,p.values())))
    need(len(d['rhs'])==len(names),'dimension mismatch')
    rhs=[]; guards=set()
    for s in d['rhs']:
        v,g=parse_expr(s,allnames)
        for z in g:
            j=simp(z.xreplace(subs))
            need(j!=0 and j.is_finite!=False,'invalid parameter denominator')
            if j.free_symbols:guards.add(j)
        rhs.append(simp(v.xreplace(subs)))
    return syms[:len(names)],rhs,sorted(guards,key=str)

def defined(g,sub):
    return all((v:=simp(a.xreplace(sub))).is_finite is True and v.is_zero is False for a in g)

