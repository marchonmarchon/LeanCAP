"""Independent HiGHS cross-check. Run with Python 3.12, SymPy 1.14 and SciPy 1.17. Use assertions."""
import numpy as np
import scipy.optimize as so
from itertools import product
from fractions import Fraction as Q
from collections import Counter
from reconcile180 import certificate
rng=np.random.default_rng(180)
counts=Counter()
num=lambda xs:np.array([float(Q(x)) for x in xs])
for i in range(300):
 n=i%3+1
 names='abc'[:n]
 p=rng.integers(-6,7,n)
 w=rng.integers(1,6,n)
 A=rng.integers(-4,5,(3,n))
 low=rng.integers(-12,6,3)
 high=low+rng.integers(0,15,3)
 d=dict(schema='leancap.reconcile/1',source='external',vary={x:[str(v),'-3','3',str(k)] for x,v,k in zip(names,p,w)},
    target=dict(bands=[[str(l),'+'.join(str(j)+'*'+x for x,j in zip(names,a)),str(h)] for a,l,h in zip(A,low,high)]))
 r=certificate(d)[1]
 def lp(obj):
    return so.linprog(obj,np.r_[A,-A],np.r_[high,-low],bounds=[(-3,3)]*n,method='highs')
 t=lp(np.zeros(n))
 assert (t.status==2)==(r['outcome']=='impossible'),(d,r,t)
 if not t.success:
    counts['excluded']+=1
    continue
 q=num(r['nearest'])
 assert np.all(A@q>=low-1e-8) and np.all(A@q<=high+1e-8)
 grad=w*w*(q-p)
 assert abs(lp(grad).fun-grad@q)<1e-7
 unique=all(abs(lp(a).fun+lp(-a).fun)<1e-8 for a in np.eye(n))
 assert r['identifiable']==unique
 counts['unique' if unique else 'multiple']+=1
 if r['robust_box']:
    counts['robust']+=1
    for v in product(*r['robust_box']):
        u=num(v)
        assert np.all(A@u>=low-1e-8) and np.all(A@u<=high+1e-8) and max(abs(u))<=3+1e-8
print(counts)
