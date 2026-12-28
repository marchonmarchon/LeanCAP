"""Independent rational enclosure audit, without Lean, mpmath or search imports."""
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path

D = 1 << 192


def require(x):
    if not x:
        raise ValueError('certificate failed')


def exponential(x):
    require(0 <= x <= 2)
    # Horner expansion, degree 36. Tail <= twice first omitted term.
    p = Q(1)
    for k in range(36,0,-1):
        p = 1+x*p/k
    eps = Q(2**38,factorial(37))
    return Q(int(p*D),D), Q(int((p+eps)*D)+1,D)


def square(x):
    return min(x[0]**2,x[1]**2,0 if x[0]<=0<=x[1] else x[0]**2),max(a*a for a in x)


def audit(c,w):
    m = len(w)
    x = [Q(t,D) for t in c['x']]
    r,l,h = [Q(c[k],D) for k in ('r','lo','hi')]
    require(r>0 and l<h and len(x)==m and len(c['B'])==m)
    # Dense lower/upper matrices to avoid sharing sparse logic with search.
    J = [[(0,0)]*m for _ in range(m)]
    F = []
    if m==2:
        F.append((16*x[1]+x[0]**3-x[0],)*2)
        J[0] = [tuple(3*t-1 for t in square((x[0]-r,x[0]+r))), (16,16)]
    else:
        require(x[-1] > r)
        u = [0]+x[:-1]+[0]
        for i in range(16):
            d = 289*(2*u[i+1]-u[i]-u[i+2])
            e,f = exponential(x[i])
            F.append((d-x[-1]*f,d-x[-1]*e))
            a,b = exponential(x[i]-r)[0],exponential(x[i]+r)[1]
            for j in range(16):
                if abs(j-i)==1:
                    J[i][j] = (-289,-289)
            J[i][i] = (578-(x[-1]+r)*b,578-(x[-1]-r)*a)
            J[i][-1] = (-b,-a)
    y = sum(a*b for a,b in zip(x,w))
    F.append((y-h,y-l))
    J[-1] = [(t,t) for t in w]

    def dot(row,col):
        a,b = 0,0
        for v,(t,u) in zip(row,col):
            if t or u:
                a += v*(t if v>=0 else u)
                b += v*(u if v>=0 else t)
        return a,b

    Y=Z=0
    for i,raw in enumerate(c['B']):
        require(len(raw)==m)
        row=[Q(t,D) for t in raw]
        Y=max(Y,*map(abs,dot(row,F)))
        Z=max(Z,sum(max(abs(int(i==j)-a) for a in dot(row,col))
                    for j,col in enumerate(zip(*J))))
    require(4*Y<=r and 2*Z<=1)
    return Y/r,Z


for name in ('cubic','bratu'):
    data=json.loads(Path(name+'08.json').read_text())
    w=data['normal']
    parts=data['pieces']
    require(w==([16,1] if name=='cubic' else [1,2,3,4,5,5,6,6,6,6,5,5,4,3,2,1,0]))
    stats=[audit(c,w) for c in parts]
    for a,b in zip(parts,parts[1:]):
        require(a['hi']==b['lo'])
        require(max(abs(x-y) for x,y in zip(a['x'],b['x']))*2+a['r']<=2*b['r'])
    if name=='cubic':
        require(parts[0]['lo']==-16*D and parts[-1]['hi']==16*D)
    else:
        z=json.loads(Path('full16.json').read_text())['x']
        v=z[:16]+z[-1:]
        s=sum(a*b for a,b in zip(v,w))
        rad=(D>>80)
        margin=sum(map(abs,w))*rad
        require(parts[1]['lo']<s-margin and s+margin<parts[1]['hi'])
        require(max(abs(a-b) for a,b in zip(v,parts[1]['x']))+rad<=parts[1]['r'])
    print(name,len(parts),'charts, max Y/r and Q (rounded)',*[float(max(v)) for v in zip(*stats)])
