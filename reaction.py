"""Discovery for two coupled fields. No elimination or imposed symmetry."""
import json,sys
from mpmath import mp
mp.dps=80
S=1<<192
n=5

def lap(a,i):
    return 2*a[i]-(a[i-1] if i else 0)-(a[i+1] if i+1<n else 0)


def equations(*x):
    u,v,p,q,t = x[:n],x[n:2*n],x[2*n:3*n],x[3*n:4*n],x[-1]
    return mp.matrix(
        [lap(u,i)+u[i]*v[i]-u[i]**2-t for i in range(n)] +
        [2*lap(v,i)+2*v[i]+v[i]**2-u[i] for i in range(n)] +
        [lap(p,i)+(v[i]-2*u[i])*p[i]+u[i]*q[i] for i in range(n)] +
        [2*lap(q,i)+(2+2*v[i])*q[i]-p[i] for i in range(n)] + [p[0]-1])


def discover():
    d=[mp.sin(mp.pi*(i+1)/(n+1))*(1+mp.mpf(i)/100) for i in range(n)]
    x=mp.matrix([a/5 for a in d]+[a/14 for a in d]+[2*a for a in d]+
                [a*mp.mpf('0.7') for a in d]+[mp.mpf('0.02')])
    for _ in range(20):
        r=equations(*x)
        J=mp.jacobian(equations,x)
        if mp.norm(r,mp.inf)<mp.mpf('1e-68'):
            break
        x-=mp.lu_solve(J,r)
    else:
        raise ArithmeticError('Newton failed')
    def enc(row):
        return [int(mp.nint(a*S)) for a in row]
    print('reaction fold estimate',mp.nstr(x[20],40),'residual',mp.nstr(mp.norm(r,mp.inf),4))
    return dict(n=2*n,x=enc(x),B=list(map(enc,(J**-1).tolist())))


if __name__=='__main__':
    with open(sys.argv[1],'w') as f:
        json.dump(discover(),f,separators=(',',':'))
        f.write('\n')
