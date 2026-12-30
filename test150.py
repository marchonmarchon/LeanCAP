"""Exact model comparisons, rejection controls and optional Lean checks."""
from spectrum import proposal
from classify import verify
import json, random, sys
from pathlib import Path
import sympy as sp

def check():
    examples = Path('examples150')
    for name,claim in [('rotation','Quiet'),('decay','Stable'),('uniform','Quiet'),
                       ('growing','Growing'),('damped','Stable')]:
        text=(examples/(name+'.json')).read_text()
        src,d=proposal(text)
        assert d['claim']==claim
        if '--lean' in sys.argv:
            verify(src,spectral=True)
            print('PASS',name,flush=True)
    if '--lean' in sys.argv:
        for old,new in [('440)*d0','441)*d0'),('Stable P','Growing P')]:
            assert old in src
            try:verify(src.replace(old,new),spectral=True)
            except ValueError as err:
                assert 'error' in str(err)
            else:raise AssertionError(old)
            print('PASS rejected',new,flush=True)
    rng=random.Random(150)
    for n in [2,3]:
        for _ in range(40):
            p=[rng.randint(-3,3) for i in range(n)]
            X=sp.symbols('x:'+str(n))
            forms=[]
            for i in range(n):
                f=sum(rng.randint(-4,4)*x**rng.randint(1,4) for x in X)+X[i]*X[0]
                forms.append(f-f.subs(dict(zip(X,p))))
            off=sp.Matrix(n,n,lambda i,j:rng.randint(-3,3))
            J=sp.Matrix(forms).jacobian(X).subs(dict(zip(X,p)))
            m=dict(schema='leancap.spectrum/1',point=list(map(str,p)),
                   field=[[[str(v),*k] for k,v in sp.Poly(f,*X).terms()] for f in forms],
                   offset=[list(map(str,row)) for row in off.tolist()])
            d=proposal(json.dumps(m))[1]
            assert d['jacobian']==[list(map(str,row)) for row in J.tolist()]
            assert d['monic_coefficients']==list(map(str,(J+off).charpoly().all_coeffs()[1:]))
    for err in [dict(point=['0','0']),dict(point=['1.0','1']),dict(offset=[]),
                dict(field=[[['1',True,0]],[]]),dict(field=[[['1',3,2]],[]]),dict(extra=0)]:
        try:proposal(json.dumps(json.loads((examples/'decay.json').read_text())|err))
        except ValueError:pass
        else:raise AssertionError(err)
    print('PASS 80 SymPy comparisons and 6 rejection controls')
if __name__=='__main__':check()
