"""Untrusted Newton search. All 2n+1 coordinates are free."""
import json
import sys
from mpmath import mp
from full_bratu import S, check


def generate(n):
    mp.dps = 75
    t = [mp.mpf(i+1)/(n+1) for i in range(n)]
    x = mp.matrix([mp.mpf('4.7')*s*(1-s)*(1+s/50) for s in t] +
                  [mp.sin(mp.pi*s)/mp.sin(mp.pi*t[0])*(1+s/100) for s in t] + [3.5])
    d = (n+1)**2
    m = 2*n+1
    for _ in range(15):
        f, j = mp.matrix(m, 1), mp.matrix(m)
        for i in range(n):
            e, v, p = mp.exp(x[i]), x[n+i], x[2*n]
            for k in (0, n):
                a = k+i
                j[a, a] = 2*d-p*e
                j[a, 2*n] = -e*(v if k else 1)
                f[a] = 2*d*x[a]+p*j[a, 2*n]
                for b in (i-1, i+1):
                    if 0 <= b < n:
                        j[a, k+b] = -d
                        f[a] -= d*x[k+b]
            j[n+i, i] = -p*e*v
        f[2*n], j[2*n, n] = x[n]-1, 1
        if mp.norm(f, mp.inf) < mp.mpf('1e-65'):
            break
        x -= mp.lu_solve(j, f)
    else:
        raise ValueError('no convergence')
    def encode(row):
        return [int(mp.nint(y*S)) for y in row]
    return dict(n=n, x=encode(x), B=list(map(encode, (j**-1).tolist())))


if __name__ == '__main__':
    cert = generate(int(sys.argv[1]))
    check(cert)
    if len(sys.argv) == 3:
        with open(sys.argv[2], 'w') as out:
            json.dump(cert, out, separators=(',', ':'))
            out.write('\n')
