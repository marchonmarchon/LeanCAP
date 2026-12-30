"""Independent determinant checks plus optional exact-spectrum Lean replay."""
import json, sys, itertools, tempfile
from pathlib import Path
from fractions import Fraction as Q
from certify160 import generate
from batch160 import batch


def determinant_at(d,t):
    # Direct derivative of each input term and Leibniz determinant.
    point = list(map(Q,d['point']))
    n = len(point)
    A = [[Q(t if i==j else 0) for j in range(n)] for i in range(n)]
    for i,row in enumerate(d['field']):
        for c,*powers in row:
            for j,p in enumerate(powers):
                if not p: continue
                u=Q(c)*p
                for k,q in enumerate(powers):
                    u*=point[k]**(q-int(j==k))
                A[i][j]-=u
    total=Q()
    for s in itertools.permutations(range(n)):
        term=Q(1)
        for i,j in enumerate(s):
            term*=A[i][j]*(-1)**sum(k>j for k in s[:i])
        total+=term
    return total


def check():
    f=Path('examples160')
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        for path in sorted((f/'published').glob('*.json')):
            d=json.loads(path.read_text())
            assert set(d)=={'field','point','schema'}
            d.update(schema='leancap.enclose/1',exact=True)
            text=json.dumps(d)
            c=list(map(Q,generate(text)[1]['nominal_spectrum_polynomial']))
            # These twelve examples are cyclic. General matrices need not be.
            n=len(d['point'])
            assert len(c)==n+1
            for t in range(-2,n-1):
                assert sum(a*t**(n-i) for i,a in enumerate(c))==determinant_at(d,t)
            (root/path.name).write_text(text)
        assert len(list(root.glob('*.json')))==12
        print('PASS exact determinant interpolation for twelve published inputs',flush=True)
        j=json.loads((f/'jordan.json').read_text())
        assert generate(json.dumps(j))[1]['nominal_spectrum_polynomial']==['1','4','5','4','4']
        j['field']=[[['-2',*[int(i==k) for k in range(4)]]] for i in range(4)]
        assert generate(json.dumps(j))[1]['nominal_spectrum_polynomial']==['1','2']
        (root/'Repeated.json').write_text(json.dumps(j))
        if '--lean' in sys.argv:
            batch(root,root/'proofs')
if __name__=='__main__':check()
