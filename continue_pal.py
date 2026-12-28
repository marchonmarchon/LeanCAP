"""Untrusted pseudo-arclength predictor/corrector and dyadic witness search."""
import json
from mpmath import mp
from full_bratu import S, expbox, scale, mul, plus, require
mp.dps = 70
with open('full16.json') as src:
    seed = json.load(src)['x']
normal = [round(x/S) for x in seed[16:32]] + [0]


def solve(x, t, w):
    m = len(x)
    for _ in range(15):
        f, j = mp.matrix(m, 1), mp.matrix(m)
        if m == 2:
            f[0] = 16*x[1]-x[0]+x[0]**3
            j[0,0], j[0,1] = 3*x[0]**2-1, 16
        else:
            for i in range(m-1):
                e = mp.exp(x[i])
                f[i] = 578*x[i]-x[m-1]*e
                j[i,i], j[i,m-1] = 578-x[m-1]*e, -e
                for k in [i-1,i+1]:
                    if 0 <= k < m-1:
                        f[i] -= 289*x[k]
                        j[i,k] = -289
        for k in range(m):
            j[m-1,k] = w[k]
        f[m-1] = mp.fdot(w,x)-t
        if mp.norm(f,mp.inf) < mp.mpf('1e-57'):
            return x, j**-1
        x = x - mp.lu_solve(j,f)
    raise ValueError('Newton failed')


def assess(c, w):
    x, B, r, l, h = [c[k] for k in ('x','B','r','lo','hi')]
    m = len(w)
    box = [(a-r,a+r) for a in x]
    if m == 2:
        f = [plus((16*x[1]-x[0],)*2, mul((x[0],)*2,mul((x[0],)*2,(x[0],)*2)))]
        j = [{0:plus((-S,)*2,scale(3,mul(box[0],box[0]))),1:(16*S,)*2}]
    else:
        f, j = [], []
        for i in range(m-1):
            e = expbox(box[i])
            row = {i:plus((578*S,)*2,scale(-1,mul(box[-1],e))),m-1:scale(-1,e)}
            v = 578*x[i]
            for k in (i-1,i+1):
                if 0 <= k < m-1:
                    row[k] = (-289*S,)*2
                    v -= 289*x[k]
            f.append(plus((v,)*2,scale(-1,mul((x[-1],)*2,expbox((x[i],)*2)))))
            j.append(row)
    t = sum(a*b for a,b in zip(x,w))
    f.append((t-h,t-l))
    j.append({i:(b*S,)*2 for i,b in enumerate(w)})
    Y = Q = 0
    for i,b in enumerate(B):
        y = (0,0)
        d = [(0,0)]*m
        d[i] = (S*S,)*2
        for k,a in enumerate(b):
            y = plus(y,scale(a,f[k]))
            for z,v in j[k].items():
                d[z] = plus(d[z],scale(-a,v))
        Y = max(Y,*map(abs,y))
        Q = max(Q,sum(max(map(abs,v)) for v in d))
    return Y,Q


def search(x,w,lo,hi,trial):
    t = lo
    out = []
    z,A = solve(x,mp.mpf(t)/S,w)
    rejected = 0
    while t < hi:
        step = min(trial,hi-t)
        for _ in range(20):
            mid = mp.mpf(2*t+step)/(2*S)
            p = z + A[:,len(w)-1]*(mid-mp.mpf(t)/S)
            a,M = solve(p,mid,w)
            def enc(y):
                return [int(mp.nint(v*S)) for v in y]
            c = dict(x=enc(a),B=list(map(enc,M.tolist())),lo=t,hi=t+step)
            for k in range(1 if len(w)==2 else 3,18):
                c['r'] = S >> k
                y,q = assess(c,w)
                if 5*y <= S*c['r'] and 5*q <= 2*S*S:
                    break
            else:
                rejected += 1
                step //= 2
                continue
            if out:
                old = out[-1]
                if max(2*abs(i-j) for i,j in zip(old['x'],c['x']))+old['r'] > 2*c['r']:
                    raise ValueError('incompatible radii')
            out.append(c)
            z,A = a,M
            t += step
            trial = min(step*2,hi-t)
            break
        else:
            raise ValueError('step exhausted')
    return out,rejected


if __name__ == '__main__':
    x = mp.matrix([mp.mpf(a)/S for a in seed[:16]+seed[-1:]])
    mid = sum(a*b for a,b in zip(seed,normal))
    for name,args in [('cubic',(mp.matrix([-1,0]),[16,1],-16*S,16*S,16*S)),
                      ('bratu',(x,normal,mid-3*S//2,mid+3*S//2,2*S))]:
        pieces,failed = search(*args)
        print(name, len(pieces), failed,[(a['lo']/S,a['r']/S) for a in pieces[:24]])
        with open(name+'08.json','w') as file:
            json.dump(dict(normal=args[1],pieces=pieces),file)
