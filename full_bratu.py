"""Integer interval verifier for augmented Dirichlet Bratu. No generator imports."""
import json
from math import factorial
from time import perf_counter

S = 1 << 192
R = S >> 80


def require(ok, label):
    if not ok:
        raise ValueError(label)


def scale(k, x):
    a, b = k*x[0], k*x[1]
    return min(a, b), max(a, b)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def mul(x, y):
    z = [a*b for a in x for b in y]
    return min(z)//S, -(-max(z)//S)


def expbox(x):
    require(0 <= x[0] <= x[1] <= 2*S, 'exp domain')
    require(2*2**65*S < factorial(65), 'Taylor tail')
    total = term = (S, S)
    for i in range(1, 65):
        term = (term[0]*x[0]//(i*S), -((-term[1]*x[1])//(i*S)))
        total = plus(total, term)
    return total[0], total[1]+1


def system(x, n, r):
    u = [(a-r, a+r) for a in x[:n]]
    v = [(a-r, a+r) for a in x[n:2*n]]
    p = x[-1]-r, x[-1]+r
    require(p[0] > 0 and all(a > 0 for a, _ in v), 'sign')
    d = (n+1)**2
    f, j = [], []
    for k, w in ((0, u), (n, v)):
        for i, y in enumerate(w):
            e = expbox(u[i])
            h = scale(-1, mul(p, e))
            row = {i+k: plus((2*d*S,)*2, h), 2*n: scale(-1, mul(e, y) if k else e)}
            b = plus(scale(2*d, y), mul(h, y) if k else h)
            if k:
                row[i] = mul(h, y)
            for z in (i-1, i+1):
                if 0 <= z < n:
                    b = plus(b, scale(-d, w[z]))
                    row[z+k] = (-d*S,)*2
            f.append(b)
            j.append(row)
    return f+[plus(v[0], (-S, -S))], j+[{n: (S, S)}]


def check(cert, expected=None):
    start = perf_counter()
    n, x, B = cert['n'], cert['x'], cert['B']
    require(type(n) is int and n >= 2 and expected in (None, n), 'dimension')
    m = 2*n+1
    require(len(B) == m and all(len(a) == m and all(type(t) is int for t in a)
                                for a in [x]+B), 'shape')
    f, _ = system(x, n, 0)
    _, j = system(x, n, R)
    Y = Q = 0
    for i, row in enumerate(B):
        residual = (0, 0)
        defect = [(0, 0)]*m
        defect[i] = (S*S, S*S)
        for k, a in enumerate(row):
            residual = plus(residual, scale(a, f[k]))
            for col, val in j[k].items():
                defect[col] = plus(defect[col], scale(-a, val))
        Y = max(Y, *map(abs, residual))
        Q = max(Q, sum(max(map(abs, t)) for t in defect))
    require(Q < S*S and Y*S + Q*R < S*S*R, 'contraction')
    if n == 16:
        require(abs(x[0]*10**32-22832555909489785219741226654842*S)
                + R*10**32 < S*10**22, 'first node')
        require(abs(x[-1]*10**32-289*1213667259000263590697088118168*S)
                + R*10**32 < 289*S*10**10, 'parameter')
    print(f'PASS n={n} variables={m} nnz={sum(map(len,j))} Y~{Y/S**2:.4g} '
          f'Q~{Q/S**2:.4g} radius=2^-80 check={perf_counter()-start:.5f}s')
    return Y, Q


if __name__ == '__main__':
    with open('full16.json') as src:
        c = json.load(src)
    check(c, 16)
    for row, i, val, why in [(c['B'][0], 0, S, 'contraction'),
                             (c['x'], -1, 4*S, 'contraction'),
                             (c['x'], 0, 3*S, 'exp domain')]:
        old, row[i] = row[i], val
        try:
            check(c, 16)
        except ValueError as error:
            require(str(error) == why, 'wrong rejection')
            print('PASS rejected mutation:', why)
        else:
            raise ValueError('mutation accepted')
        finally:
            row[i] = old
