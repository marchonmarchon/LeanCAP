"""Optional exact positive real eigenpair proposal. All identities go through Lean."""
def propose(M):
    import sympy as s
    t=s.Symbol('t')
    A=s.Matrix(M)
    n=len(M)
    P=s.Poly(A.charpoly(t).as_expr(),t,domain=s.QQ)
    def poly(x):
        coeff=s.Poly(x,t,domain=s.QQ)
        return '('+' + '.join(f'({v})*t^{i}' for (i,),v in coeff.terms())+')'
    for f,_ in P.factor_list()[1]:
        for (l,h),_ in f.intervals(eps=s.Rational(1,100)):
            if l<=0 or f.degree()>4:continue
            if f.eval(l)>0:f=-f
            B=A-t*s.eye(n)
            if f.degree()==1:
                vec=B.subs(t,l).nullspace()[0]
                k=next(i for i,x in enumerate(vec) if x!=0)
                vec=vec/vec[k]
            else:
                adj=B.adjugate()
                k=next((i for i in range(n) if s.rem(adj[i,i],f.as_expr(),t)!=0),None)
                if k is None:continue
                inv=s.invert(adj[k,k],f.as_expr(),t)
                vec=adj[:,k].applyfunc(lambda x:s.rem(x*inv,f.as_expr(),t))
            quo=[s.cancel(x/f.as_expr()) for x in B*vec]
            assert all(x.is_polynomial(t) for x in quo)
            vals=[poly(x) for x in vec]
            body=vals[-1]
            for i in reversed(range(n-1)):
                body=f'if j.val = {i} then {vals[i]} else ({body})'
            goal=f'∃ t : ℝ, 0 < t ∧ ({l}:ℝ) ≤ t ∧ t ≤ ({h}:ℝ) ∧ Eigen M t'
            lines=[f'def p (t : ℝ) := {poly(f.as_expr())}',
                   f'def v (t : ℝ) (j : Fin {n}) : ℝ := {body}',
                   f'theorem positive : {goal} := by',
                   f'  apply witness M ({l}) ({h}) p v {k}',
                   '  · norm_num','  · norm_num','  · unfold p; fun_prop',
                   '  · norm_num [p]','  · norm_num [p]','  · intro t; norm_num [v]',
                   '  · intro t ht i','    unfold p at ht','    fin_cases i']
            for q in quo:
                lines.append('    · norm_num [M, v, Fin.sum_univ_succ] <;> linear_combination '+poly(q)+' * ht')
            return lines,goal,[str(l),str(h)]
    return None
