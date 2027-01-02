"""Untrusted search for polynomial eigenpairs with a right-half-plane root."""
from math import comb, lcm


def transformed(coeff, degree, m, center):
    """Coefficients of m^degree q((p+z)/m) as integer pairs."""
    x,y = center
    powers = [(1,0)]
    for _ in range(degree):
        a,b = powers[-1]
        powers.append((a*x-b*y,b*x+a*y))
    out = [[0,0] for _ in range(degree+1)]
    for j,c in enumerate(coeff):
        for i in range(j+1):
            scale = c*m**(degree-j)*comb(j,i)
            for k in (0,1):
                out[i][k] += scale*powers[j-i][k]
    return list(map(tuple,out))


def disk(f):
    coeff = list(map(int,reversed(f.all_coeffs())))
    for precision in (24,60,140):
        try:
            roots = f.nroots(n=precision,maxsteps=200)
        except Exception:
            continue
        candidates = [r.as_real_imag() for r in roots]
        for x,y in sorted(candidates,key=lambda p:p[0],reverse=True):
            if x<=0 or y<0:
                continue
            for j in range(1,21):
                m = j*10**(precision//2 if precision>24 else 5)
                p = (int(round(x*m)),int(round(y*m)))
                if p[0]<=1:
                    continue
                cs = transformed(coeff,f.degree(),m,p)
                norms = [abs(a)+abs(b) for a,b in cs]
                if max(norms[0]+sum(norms[2:]),sum(i*t for i,t in enumerate(norms) if i>1)) < max(map(abs,cs[1])):
                    return m,p,cs
    return None


def polynomial_vector(T,f):
    """Find an eigenvector modulo the irreducible factor f, fixing one coordinate to 1."""
    from sympy import Matrix, Poly, QQ, eye, zeros
    n = T.rows
    d = f.degree()
    R = eye(n)
    operators = [R]
    for c in f.all_coeffs()[1:]:
        R = T*R+c*eye(n)
        operators.append(R)
    seed = R.nullspace()[0]
    cols = Matrix.hstack(*(M*seed for M in operators[:-1]))
    q = [Poly.from_list(list(cols[i,:]),f.gen,domain=QQ) for i in range(n)]
    k = next(i for i,v in enumerate(q) if not v.is_zero)
    g = f.set_domain(QQ)
    inv = q[k].invert(g)
    q = [(v*inv).rem(g) for v in q]
    den = lcm(*(int(c.q) for v in q for c in v.all_coeffs()))
    return k,[[int(den*v.nth(i)) for i in range(d)] for v in q]


def solve(rows):
    from sympy import Matrix, Rational, Poly
    A = Matrix([[Rational(int(a),int(b)) for a,b in zip(r[::2],r[1::2])] for r in rows])
    D = lcm(*(int(x.q) for x in A))
    T = D*A
    factors = Poly(T.charpoly().as_expr()).factor_list()[1]
    for f,_ in sorted(factors,key=lambda item:item[0].degree()):
        hit = disk(f)
        if hit is None:
            continue
        m,p,cs = hit
        k,qs = polynomial_vector(T,f)
        vectors = list(map(list,zip(*(transformed(q,f.degree()-1,m,p) for q in qs))))
        u = [(-a,-b) for a,b in vectors[-1]]
        vectors.append([(0,0)]*len(rows))
        B = [list(map(int,r)) for r in (m*T).tolist()]
        return D*m,B,p,u,k,cs,vectors
    raise ValueError('No strict growing-mode witness found')


def definitions(rows,label):
    if label!='growing':
        raise ValueError('A growth certificate requires a growing claim')
    try:
        s,B,p,u,k,cs,v = solve(rows)
    except Exception as exc:
        raise ValueError('No growth witness obtained. Spectrum remains unverified.') from exc
    n = len(rows)
    tail = ','.join(f'({a},gv {w})' for a,w in zip(cs[2:],v[2:],strict=True))
    return [
        'open Trusted.Growth',
        f'def growthHint : Hint {n} := ⟨{s},Trusted.Lyap.mat {B},{p},gv {u},{k},',
        f'  {cs[0]},gv {v[0]},{cs[1]},gv {v[1]},[{tail}]⟩']


def emit(rows,label,lines):
    hints = definitions(rows,label)
    lines += [hints[0],
        'def parsedRows : Trusted.Tri.Rows := (inputTable.mapM (fun (r : Line) => r.mapM number)).getD []',
        *hints[1:],
        'theorem explicit_model : Trusted.Growth.Certified (render inputTable) .growing := by',
        '  exact Trusted.Growth.sound inputTable parsedRows growthHint',
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '#print axioms explicit_model','#eval IO.println ("MODEL " ++ render inputTable)']
    return '\n'.join(lines)+'\n'