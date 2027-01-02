"""Untrusted rational semisimple reduction and paired root search."""
from math import lcm
from growth_hint import polynomial_vector, transformed
from lyap_hint import literal


def array(M):
    if any(x.is_Integer is not True for x in M):
        raise ValueError('Failed to clear denominators')
    return [list(map(int,r)) for r in M.tolist()]


def evaluate(f,T):
    from sympy import eye, zeros
    R = zeros(T.rows)
    for c in f.all_coeffs():
        R = R*T+c*eye(T.rows)
    return R


def axis_disk(f):
    coeff = list(map(int,reversed(f.all_coeffs())))
    for precision in (24,60,140):
        try:
            roots = f.nroots(n=precision,maxsteps=200)
        except Exception:
            continue
        for r in roots:
            x,y = r.as_real_imag()
            if y<0:
                continue
            m = 10**(precision//2 if precision>24 else 5)
            p = (0,int(round(y*m)))
            cs = transformed(coeff,f.degree(),m,p)
            norms = [abs(a)+abs(b) for a,b in cs]
            if max(norms[0]+sum(norms[2:]),sum(i*t for i,t in enumerate(norms) if i>1)) < max(map(abs,cs[1])):
                return m,p,cs
    raise ValueError('No paired root disk')


def vector_data(T,f,m,p):
    k,qs = polynomial_vector(T,f)
    v = list(map(list,zip(*(transformed(q,f.degree()-1,m,p) for q in qs))))
    u = [(-a,-b) for a,b in v[-1]]
    v.append([(0,0)]*T.rows)
    return k,u,v


def solve(rows):
    from sympy import Matrix, Poly, Rational, eye, zeros, diag
    n = len(rows)
    A = Matrix([[Rational(int(a),int(b)) for a,b in zip(r[::2],r[1::2])] for r in rows])
    D = lcm(*(int(x.q) for x in A))
    T = D*A
    F = Poly(T.charpoly().as_expr()).sqf_part()
    axis = [f for f,_ in F.factor_list()[1] if f.as_expr()==f.gen or all(i%2==0 for (i,) in f.monoms())]
    if not axis:
        raise ValueError('Missing axis factor')
    f = min(axis,key=lambda q:q.degree())
    m,p,cs = axis_disk(f)
    paired = [(sign*D*m,array(sign*m*T),*vector_data(sign*T,f,m,p)) for sign in (1,-1)]
    # Newton iteration in the rational matrix algebra removes nilpotent parts.
    S = T
    for _ in range(n.bit_length()):
        E = evaluate(F,S)
        if E.is_zero_matrix:
            break
        S = S-E*evaluate(F.diff(),S).inv()
    if not evaluate(F,S).is_zero_matrix:
        raise ValueError('Reduction did not close')
    R = eye(n)
    for f in axis:
        R = R*evaluate(f,S)
    R *= lcm(*(int(x.q) for x in R))
    scale = lcm(*(int(x.q) for x in S))
    B,S = scale*T,scale*S
    N = B-S
    powers = []
    X = N
    while not X.is_zero_matrix and len(powers)<n:
        X = X*N
        powers.append(array(X))
    if not X.is_zero_matrix:
        raise ValueError('Non-nilpotent correction')
    # Project the identity onto the kernel of X ↦ SᵀX+XS along its image.
    idx = [(i,j) for i in range(n) for j in range(i,n)]
    col = {ij:k for k,ij in enumerate(idx)}
    H = zeros(len(idx))
    for r,(i,j) in enumerate(idx):
        for k in range(n):
            H[r,col[min(k,j),max(k,j)]] += S[k,i]
            H[r,col[min(i,k),max(i,k)]] += S[k,j]
    K = Matrix.hstack(*H.nullspace())
    W = Matrix.hstack(*H.T.nullspace()).T
    Q = -R.T*R
    M = H.row_join(K).col_join(W.row_join(zeros(W.rows,K.cols)))
    rhs = Matrix([Q[i,j] for i,j in idx]).col_join(W*Matrix([int(i==j) for i,j in idx]))
    num,den = M.to_DM().solve_den(rhs.to_DM())
    a = num.to_Matrix()/int(den)
    P = Matrix(n,n,lambda i,j:a[col[min(i,j),max(i,j)]])
    if S.T*P+P*S!=Q:
        raise ValueError('Dissipation identity failed')
    eps = 1/(1+P.inv().trace())
    if eps<=0:
        raise ValueError('No positive shift')
    L,J = (P-eps*eye(n)).LDLdecomposition(hermitian=False)
    if any(J[i,i].is_positive is not True for i in range(n)):
        raise ValueError('No positive Gram factor')
    sizes = [lcm(*(int(x.q) for x in L[:,i])) for i in range(n)]
    L = diag(*sizes)*L.T
    weights = [J[i,i]/sizes[i]**2 for i in range(n)]
    c = lcm(*(int(x.q) for x in [*P,eps,*weights]))
    return (D*scale,array(B),array(N),array(S),powers,array(c*P),int(c*eps),array(L),
            [int(c*x) for x in weights],c,array(R)),paired,p,cs


def definitions(rows):
    try:
        bound,pair,p,cs = solve(rows)
    except Exception as exc:
        raise ValueError('No neutral witness obtained. Spectrum remains unverified.') from exc
    n = len(rows)
    s,B,N,S,powers,P,b,L,d,c,R = bound
    mats = '['+','.join('mat '+literal(X) for X in powers)+']'
    lines = ['open Trusted.Growth Trusted.Lyap Trusted.Neutral',
             f'def boundHint : Bound {n} := ⟨{s},mat {B},mat {N},mat {S},{mats},',
             f'  mat {literal(P)},{literal(b)},mat {literal(L)},vector {literal(d)},{literal(c)},mat {R}⟩']
    for name,(scale,M,k,u,v) in zip(('forwardHint','reverseHint'),pair,strict=True):
        tail = ','.join(f'({a},gv {w})' for a,w in zip(cs[2:],v[2:],strict=True))
        lines += [f'def {name} : Hint {n} := ⟨{scale},mat {M},{p},gv {u},{k},',
                  f'  {cs[0]},gv {v[0]},{cs[1]},gv {v[1]},[{tail}]⟩']
    return lines


def emit(rows,label,lines):
    if label!='neutral':
        raise ValueError('Expected neutral')
    lines += definitions(rows)+[
        'def parsedRows : Trusted.Tri.Rows := (inputTable.mapM (fun (r : Line) => r.mapM number)).getD []',
        'theorem explicit_model : Trusted.Neutral.Certified (render inputTable) .neutral := by',
        '  exact Trusted.Neutral.sound inputTable parsedRows boundHint forwardHint reverseHint',
        '    '+' '.join(['(by decide +kernel)']*11),
        '#print axioms explicit_model','#eval IO.println ("MODEL " ++ render inputTable)']
    return '\n'.join(lines)+'\n'
