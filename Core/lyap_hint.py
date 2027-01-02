"""Untrusted exact witness search. A successful return has no authority."""
from math import lcm


def solve(rows):
    from sympy import Matrix, Rational, eye, zeros, diag
    n = len(rows)
    indices = range(n)
    A = Matrix([[Rational(int(a), int(b)) for a,b in zip(r[::2],r[1::2])] for r in rows])
    scale = lcm(*(int(x.q) for x in A))
    B = scale*A
    pairs = [(i,j) for i in indices for j in range(i,n)]
    col = {p:k for k,p in enumerate(pairs)}
    def slot(i,j):
        return col[min(i,j),max(i,j)]
    T = zeros(len(pairs))
    for row,(i,j) in enumerate(pairs):
        for k in indices:
            T[row,slot(k,j)] += B[k,i]
            T[row,slot(i,k)] += B[k,j]
    rhs = Matrix([-int(i==j) for i,j in pairs])
    num,den = T.to_DM().solve_den(rhs.to_DM())
    v = num.to_Matrix()/int(den)
    X = Matrix(n,n,lambda i,j:v[slot(i,j)])
    # If X is positive, its smallest eigenvalue is at least 1/(2||B||₂).
    eps = Rational(1,1+2*n*max(abs(x) for x in B))
    F,D = (X-eps*eye(n)).LDLdecomposition(hermitian=False)
    if any(D[k,k].is_positive is not True for k in indices):
        raise ValueError('No positive factorization')
    sizes = [lcm(*(int(x.q) for x in F[:,k])) for k in indices]
    L = diag(*sizes)*F.T
    weights = [D[k,k]/sizes[k]**2 for k in indices]
    c = lcm(*(int(x.q) for x in [*X,eps,*weights]))
    P,b,d = c*X,c*eps,[c*x for x in weights]
    if P != b*eye(n)+L.T*diag(*d)*L or B.T*P+P*B != -c*eye(n):
        raise ValueError('Witness reconstruction failed')
    def array(M):
        return [list(map(int,r)) for r in M.tolist()]
    return [scale,c,int(b),array(B),array(P),array(L),list(map(int,d))]


def literal(value):
    """Avoid decimal conversion limits without modifying interpreter settings."""
    if isinstance(value,list):
        return '['+', '.join(map(literal,value))+']'
    return hex(value) if value.bit_length() > 13000 else str(value)


def definitions(rows,label):
    if label != 'stable':
        raise ValueError('Lyapunov certificates support only strict stability')
    try:
        s,c,b,B,P,L,d = solve(rows)
    except Exception as exc:
        raise ValueError('No exact Lyapunov witness obtained. Stability remains unverified.') from exc
    s,c,b,B,P,L,d = map(literal,(s,c,b,B,P,L,d))
    n = len(rows)
    return [
        'open Trusted.Lyap',
        f'def hint : Witness {n} := ⟨{s},{c},{b},',
        f'  mat {B},',f'  mat {P},',f'  mat {L},',f'  vector {d}⟩']


def emit(rows,label,lines):
    hints = definitions(rows,label)
    lines += [hints[0],
        'def parsedRows : Trusted.Tri.Rows := (inputTable.mapM (fun (r : Line) => r.mapM number)).getD []',
        *hints[1:],
        'theorem explicit_model : Trusted.Lyap.Certified (render inputTable) .stable := by',
        '  exact Trusted.Lyap.sound inputTable parsedRows hint',
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '    (by decide +kernel) (by decide +kernel) (by decide +kernel)',
        '#print axioms explicit_model','#eval IO.println ("MODEL " ++ render inputTable)']
    return '\n'.join(lines)+'\n'