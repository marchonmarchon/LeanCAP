"""Exact integer replay. Only the candidate center and inverse come from search."""
import json
from pathlib import Path
from copy import deepcopy
from full_bratu import check,S,R,require


def rd_polynomial(z):
    """Input scaled by S, output scaled by S squared, zero boundary nodes."""
    u,v,a,b = ([0]+z[i:i+5]+[0] for i in (0,5,10,15))
    out=[0]*21
    for i in range(1,6):
        out[i-1]=(2*u[i]-u[i-1]-u[i+1]-z[-1])*S+u[i]*(v[i]-u[i])
        out[i+4]=(6*v[i]-2*(v[i-1]+v[i+1])-u[i])*S+v[i]*v[i]
        out[i+9]=(2*a[i]-a[i-1]-a[i+1])*S+a[i]*(v[i]-2*u[i])+b[i]*u[i]
        out[i+14]=(6*b[i]-2*(b[i-1]+b[i+1])-a[i])*S+2*b[i]*v[i]
    out[20]=(a[1]-S)*S
    return out


def shift(z,i,s):
    p=z.copy()
    p[i]+=s
    return p


def column(z,j):
    p=rd_polynomial(shift(z,j,S))
    q=rd_polynomial(shift(z,j,-S))
    require(all((x-y)%(2*S)==0 for x,y in zip(p,q)), 'integer derivative')
    return [(x-y)//(2*S) for x,y in zip(p,q)]


def rd(c):
    m=21
    z,B=c['x'],c['B']
    require(c['n']==10 and len(B)==m and all(len(row)==m and
            all(type(x)==int for x in row) for row in [z]+B),'shape')
    f=rd_polynomial(z)
    J=[column(z,j) for j in range(m)]
    variation=[[0]*m for _ in range(m)]
    for j in range(m):
        for k in range(m):
            shifted=column(shift(z,k,R),j)
            for i in range(m):
                variation[j][i]+=abs(shifted[i]-J[j][i])
    y=q=0
    for i,row in enumerate(B):
        y=max(y,abs(sum(a*b for a,b in zip(row,f))))
        q=max(q,sum(abs((S*S if i==j else 0)-sum(a*b for a,b in zip(row,J[j])))+
                    sum(abs(a)*b for a,b in zip(row,variation[j])) for j in range(m)))
    require(q*2<=S*S and y*4<=R*S*S,'contraction')
    print('PASS RD 21 variables Y~%.6g Q~%.6g'%(y/S**3,q/S**2))


def audit():
    for name,ver,lo,hi in [('RD',rd,2754006947097353158833,2754006947097353158834),
                ('B32',lambda c: check(c,32),351215155227051274976275,351215155227051274976276)]:
        c=json.loads(Path(name+'.json').read_text())
        ver(c)
        z=c['x']
        require(min(z)>R and lo*S<(z[-1]-R)*10**23 and
                (z[-1]+R)*10**23<hi*S,'location')
        for kind in ('parameter','inverse','normalization'):
            bad=deepcopy(c)
            if kind=='parameter':
                bad['x'][-1]+=S//100
            elif kind=='inverse':
                bad['B'][0]=[0]*len(z)
            else:
                bad['x'][c['n']]+=S//100
            try:
                ver(bad)
            except ValueError as e:
                require(str(e)=='contraction','unexpected error')
            else:
                raise AssertionError('bad candidate accepted')
        print('PASS',name,'positivity, enclosure and three rejection tests')


if __name__=='__main__':
    audit()
