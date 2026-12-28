"""Independent corner enumeration for the three small manuscript examples.
No imports from discovery, the certificate checker or the Lean exporter.
This checks containment geometry only. It cannot establish existence.
"""
import json
from fractions import Fraction
from itertools import product
from pathlib import Path

root = Path(__file__).resolve().parents[1]
unit = 2**256

def margins(chart, center, radius):
    n = len(center)
    assert n == len(chart['normal']) == len(chart['center'])
    assert 0 < radius and chart['lo'] < chart['hi']
    box, phase = [], []
    for signs in product((-1, 1), repeat=n):
        corner = [x + s*radius for x,s in zip(center,signs,strict=True)]
        dist = max(abs(x-c) for x,c in zip(corner,chart['center'],strict=True))
        value = sum(x*w for x,w in zip(corner,chart['normal'],strict=True))
        box.append(chart['radius']-dist)
        phase.append(min(value-chart['lo'],chart['hi']-value))
    assert min(box) >= 0 and min(phase) > 0
    return Fraction(min(box),unit), Fraction(min(phase),chart['hi']-chart['lo'])

def report(name, expected):
    data=json.loads((root/(name+'.path.json')).read_text())
    main=data['charts']
    assert (len(main),len(data['seams']),len(data['folds']))==expected
    results=[]
    for i,seam in enumerate(data['seams']):
        for a in main[i:i+2]:
            results.append(margins(a,seam['center'],seam['radius']))
    for item in data['folds']:
        d=item['certificate']
        n=len(data['model']['states'])
        assert len(d['center'])==2*n+1 and d['radius']==2**176
        assert 0<=item['chart']<len(main)
        results.append(margins(main[item['chart']],d['center'][:n]+d['center'][-1:],d['radius']))
    # Lower bounds rounded down at six decimal places, entirely in integers.
    def lower(q):
        k=q*10**6//1
        return f"{k//10**6}.{k%10**6:06d}"
    print(name,len(results),*[lower(min(values)) for values in zip(*results)])
    # Deliberately extend a test box beyond the first chart.
    try:
        a=main[0]
        margins(a,a['center'],a['radius']+1)
    except AssertionError:
        pass
    else:
        raise RuntimeError('failed to detect a box escaping its chart')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run without Python optimization')
    for model,counts in [('examples11/cubic',(8,7,2)),('examples11/coupled',(5,4,1)),('rc/rational',(3,2,1))]:
        report(model,counts)
