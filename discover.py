"""Untrusted search for LeanCAP sparse root certificates, with exact rational checks."""
import argparse,json
from pathlib import Path
from itertools import product
from math import prod
import sympy as sp
from sparse import rational,generate

def candidates(problem, bits=20, rounds=12, depth=30):
    if set(problem) not in ({"system"},{"system","seed"}):
        raise ValueError("expected system and optional seed")
    rows=problem["system"]
    n=len(rows)
    if n==0 or bits<1 or rounds<1 or depth<0:
        raise ValueError("invalid dimensions or search settings")
    z=sp.symbols('z:'+str(n))
    def term(pair):
        c,exponents=pair
        if len(exponents)!=n or any(type(e) is not int or e<0 for e in exponents):
            raise ValueError("expected a square polynomial system")
        return rational(c)*prod(x**e for x,e in zip(z,exponents))
    F=sp.Matrix([sum(map(term,row),sp.S.Zero) for row in rows])
    D=F.jacobian(z)
    seed=problem.get("seed")
    if seed is not None and len(seed)!=n:
        raise ValueError("wrong seed length")
    starts=[seed] if seed is not None else [[a]*n for a in (0,1,-1)]+list(
        product((1,-1),repeat=n))[:16] if n<=4 else [[a]*n for a in (0,1,-1)]
    seen=set()
    for start in starts:
        x=sp.Matrix(list(map(rational,start)))
        for step in range(rounds):
            if tuple(x) in seen: break
            seen.add(tuple(x))
            point=dict(zip(z,x))
            J=D.xreplace(point)
            if not J.det(): break
            B=J.inv()
            dx=B*F.xreplace(point)
            nxt=(x-dx).applyfunc(lambda y: sp.Rational(round(y*2**bits),2**bits))
            if nxt!=x and step+1<rounds and max(map(abs,dx))>sp.Rational(1,2**(bits-2)):
                x=nxt
                continue
            # Each degree-k monomial with coefficient b contributes
            # |b| r^k to the magnitude and k |b| r^(k-1) to the Lipschitz bound.
            shift=dict(zip(z,sp.Matrix(z)+x))
            T=sp.Matrix(z)-B*F.xreplace(shift)
            terms=[[(sum(e),abs(c)) for e,c in sp.Poly(p,*z).terms()] for p in T]
            for j in range(depth+1):
                r=sp.Rational(1,2**j)
                a=max(sum(c*r**k for k,c in row) for row in terms)
                q=max(sum((k*c*r**(k-1) for k,c in row if k),sp.S.Zero) for row in terms)
                if a<=r and q<1:
                    yield dict(system=rows,center=list(map(str,x)),radius=str(r),
                               inverse=[list(map(str,row)) for row in B.tolist()],
                               limits=[str(a),str(q)])
                    break
            x=nxt

def discover(problem,**options):
    result=next(candidates(problem,**options),None)
    if result is None:
        raise ValueError('search exhausted; no conclusion about existence')
    return result

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("input",type=Path)
    p.add_argument("--bits",type=int,default=20)
    p.add_argument("--rounds",type=int,default=12)
    p.add_argument("--depth",type=int,default=30)
    p.add_argument("--lean",help="emit Lean with this namespace instead of JSON")
    a=p.parse_args()
    d=discover(json.loads(a.input.read_text()),bits=a.bits,rounds=a.rounds,depth=a.depth)
    print(generate(d,a.lean) if a.lean else json.dumps(d,indent=2),end='' if a.lean else '\n')
