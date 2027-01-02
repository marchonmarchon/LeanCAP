"""Untrusted diagnostics. Never a source of Core certificates."""
from fractions import Fraction as F

def bound(q):
    if q.numerator.bit_length()+q.denominator.bit_length()>4096:raise ValueError('Coefficient limit')
    return q

def coefficients(t,n):
    zero=(0,)*n
    fuel=24000
    def mul(a,b):
        nonlocal fuel
        fuel-=len(a)*len(b)
        if fuel<0:raise ValueError('Polynomial expansion limit')
        out={}
        for u,x in a.items():
            for v,y in b.items():
                w=tuple(i+j for i,j in zip(u,v))
                if sum(w)>48:raise ValueError('Degree limit')
                out[w]=bound(out.get(w,0)+x*y)
        return out
    def walk(t):
        op,*a=t
        if op=='c':return {zero:bound(F(int(a[0]),int(a[1])))}
        if op=='state':
            if not 1<=int(a[0])<=n:raise ValueError('State outside dimension')
            return {tuple(int(j==int(a[0])) for j in range(1,n+1)):F(1)}
        if op not in ('+','*','/','^'):raise ValueError('Outside rational polynomial comparison')
        x=walk(a[0])
        if op=='^':
            if a[1][0]!='c' or a[1][2]!='1' or not 0<=int(a[1][1])<=24:raise ValueError('Exponent limit')
            y={zero:F(1)}
            for _ in range(int(a[1][1])):y=mul(x,y)
            return y
        y=walk(a[1])
        if op=='/':
            if a[1][0]!='c' or not y[zero]:raise ValueError('Preserve original denominator')
            return mul(x,{zero:1/y[zero]})
        if op=='*':return mul(x,y)
        for k,v in y.items():x[k]=bound(x.get(k,0)+v)
        return x
    return {k:v for k,v in walk(t).items() if v}

def gradient(t,point):
    n=len(point)
    def visit(t):
        op,*a=t
        if op=='c':return F(int(a[0]),int(a[1])),[F(0)]*n
        if op=='state':
            j=int(a[0])-1
            return point[j],[F(i==j) for i in range(n)]
        x,u=visit(a[0])
        y,v=visit(a[1])
        if op=='+':return bound(x+y),[bound(i+j) for i,j in zip(u,v)]
        if op=='*':return bound(x*y),[bound(i*y+j*x) for i,j in zip(u,v)]
        if op!='/' or not y:raise ValueError('Undefined original denominator at selected point')
        return bound(x/y),[bound((i*y-j*x)/(y*y)) for i,j in zip(u,v)]
    return visit(t)

def spectrum(literal):
    # Shift p(s) to p(s+h). The first nonzero coefficient at h=0+
    # of each Hurwitz minor tests strict left-half-plane membership after shift.
    import sympy as s
    point=list(map(F,literal['point']))
    rows=[gradient(t,point) for t in literal['trees']]
    if any(r[0] for r in rows):raise ValueError('Selected point has nonzero residual')
    return matrix_label([v for _,v in rows])

def matrix_label(values):
    import sympy as s
    M=s.Matrix([[s.Rational(q) for q in row] for row in values])
    if any(max(int(x.p).bit_length(),int(x.q).bit_length())>256 for x in M):
        raise ValueError('Jacobian coefficient budget')
    n=M.rows
    p=M.charpoly().all_coeffs()
    def minors(c):
        H=s.Matrix(n,n,lambda i,j:c[2*j-i+1] if 0<=2*j-i+1<=n else 0)
        for k in range(1,n+1):yield H[:k,:k].det(method='domain-ge')
    signs=list(minors(p))
    if all(v>0 for v in signs):return 'stable'
    if any(v<0 for v in signs):return 'growing'
    h=s.Symbol('h')
    shifted=[sum(p[j]*s.binomial(n-j,k-j)*h**(k-j) for j in range(k+1)) for k in range(n+1)]
    for v in minors(shifted):
        if s.Poly(v,h).terms()[-1][1]<=0:return 'growing'
    return 'neutral'
