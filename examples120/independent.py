"""Rational cross-check. Standard library only, no call to the LeanCAP implementation."""
import json
from pathlib import Path
from fractions import Fraction as Q

ROOT=Path(__file__).resolve().parents[1]
D=2**256

def ev(e,a):
    if isinstance(e,list):
        op,x,y=e
        assert op in ('+','*')
        return ev(x,a)+ev(y,a) if op=='+' else ev(x,a)*ev(y,a)
    return a[e] if e in a else Q(e)


def run(name,n,graph,slope,degree):
    m=json.loads((ROOT/(name+'.json')).read_text())
    atlas=json.loads((ROOT/(name+'.path.json')).read_text())
    assert m==atlas['model'] and len(m['states'])==n
    names=m['states']+[m['parameter']]
    for i in range(-8,9):
        vals=dict(zip(names,graph(Q(i,7)),strict=True))
        assert all(ev(e,vals)==0 for e in m['equations'])
    # Bound each x root by strict sign change or an exact endpoint.
    # Repeated rational evaluations do not rely on binary floating point.
    roots=[]
    for entry in atlas['folds']:
        w=entry['certificate']
        def bounds(j):
            return tuple(Q(w['center'][j]+s*w['radius'],D) for s in (-1,1))
        l,h=bounds(0)
        assert slope(l)*slope(h)<=0
        assert all(h<a or b<l for a,b in roots)
        roots.append((l,h))
        for _ in range(160):
            mid=(l+h)/2
            if slope(l)*slope(mid)<=0:
                h=mid
            else:
                l=mid
        # Check the model-specific state and parameter at the refined midpoint.
        # This last check is diagnostic. Lean supplies the proof at the true root.
        vals=graph((l+h)/2)
        for j,z in enumerate(vals):
            a,b=bounds(j if j<n else -1)
            assert a<=z<=b
        chart=atlas['charts'][entry['chart']]
        assert all(abs(y*D-x)<=chart['radius'] for y,x in zip(vals,chart['center'],strict=True))
        assert chart['lo']<sum(z*t*D for z,t in zip(vals,chart['normal'],strict=True))<chart['hi']
    assert len(roots)==degree
    print('PASS',name,'disjoint derivative brackets',degree)

if not __debug__:
    raise SystemExit('Enable Python assertions')
run('examples11/cubic',1,lambda x:[x,(x-x**3)/16],lambda x:1-3*x*x,2)
for f in ['lift','mixed']:
    run('examples120/'+f,2,lambda x:[x,x*x,(x/10**6-x**3)/16],lambda x:1-3*10**6*x*x,2)
run('examples120/quartic',1,lambda x:[x,x**4-x*x/5000+x/10**7],lambda x:4*x**3-x/2500+Q(1,10**7),3)
run('rc/rational',2,lambda x:[x,-x,Q(2,3)-x*x],lambda x:-2*x,1)
