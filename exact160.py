"""Propose an exact polynomial for the set of complex eigenvalues.
Smith decomposition is untrusted. Lean checks exclusion and realization."""
def certificate(matrix, lookup):
    import sympy as s
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.matrices.normalforms import smith_normal_decomp
    n = len(matrix)
    z = s.Symbol('z')
    pencil = s.Matrix(matrix) - z*s.eye(n)
    D, S, T = [a.to_Matrix() for a in smith_normal_decomp(
        DomainMatrix.from_Matrix(pencil).convert_to(s.QQ[z]))]
    d = s.Poly(D[-1,-1],z,domain=s.QQ)
    p = d.monic()
    L = T*s.diag(*(s.cancel(p.as_expr()/D[i,i]) for i in range(n)))*S
    v = T[:,-1]
    w = T.inv()[-1,:]
    u = S.inv()[:,-1]*d.LC()
    def poly(expr):
        a = s.Poly(s.cancel(expr),z,domain=s.QQ)
        return ' + '.join(f'({c})*z^{i}' for (i,),c in a.terms())
    lines=[f'def spectralP (z : ℂ) : ℂ := {poly(p.as_expr())}',
           f'def invScaled (z : ℂ) (i j : Fin {n}) : ℂ := '+
           lookup('ij',[[poly(L[i,j]) for j in range(n)] for i in range(n)])]
    for name,vec in [('res',u),('vec',v),('dual',w)]:
        lines.append(f'def {name} (z : ℂ) (i : Fin {n}) : ℂ := '+lookup('i',[poly(x) for x in vec]))
    goal='∀ z : ℂ, Eigen M z ↔ spectralP z = 0'
    lines += [f'theorem complete : {goal} := by',
        '  apply exactSpectrum M spectralP invScaled res vec dual',
        '  · intro z i j',
        '    fin_cases i <;> fin_cases j <;> norm_num [M, spectralP, invScaled, Fin.sum_univ_succ] <;> ring',
        '  · intro z',
        '    norm_num [dual, vec, Fin.sum_univ_succ] <;> ring',
        '  · intro z i',
        '    fin_cases i <;> norm_num [M, vec, res, spectralP, Fin.sum_univ_succ] <;> ring']
    return lines,goal,[str(c) for c in p.all_coeffs()]
