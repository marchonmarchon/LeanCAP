"""Scalar interval Newton proposals with independent monotone root certificates."""
from nonlinear190 import require,Q,q,value,lit,expr,enclosure,signs,positive


def newton(d):
    require(set(d)=={'schema','interval','coefficients','rounds'} and
            type(d['interval']) is list and len(d['interval'])==2 and
            type(d['coefficients']) is list and 2<=len(d['coefficients'])<=5 and
            type(d['rounds']) is int and 1<=d['rounds']<=12,'bad scalar input')
    a,b=map(q,d['interval'])
    p={(i,):q(c) for i,c in enumerate(d['coefficients']) if q(c)}
    require(a<b,'empty interval')
    dp={(i-1,):i*c for (i,),c in p.items() if i}
    if enclosure(dp,[(a,b)])[1]<0:
        p={k:-c for k,c in p.items()}
        dp={k:-c for k,c in dp.items()}
    f=lambda x:value(p,[x])
    require(enclosure(dp,[(a,b)])[0]>0 and f(a)<=0<=f(b),'no monotone bracket')
    l,u=a,b
    trace=[]
    scale=10**12
    for _ in range(d['rounds']):
        if l==u: break
        m=(l+u)/2
        bounds=enclosure(dp,[(l,u)])
        require(bounds[0]>0,'derivative includes zero')
        left,right=sorted(m-f(m)/v for v in bounds)
        l=max(l,Q((left*scale)//1,scale))
        u=min(u,Q(-((-right*scale)//1),scale))
        require(l<=u and f(l)<=0<=f(u),'lost enclosure')
        trace.append([str(l),str(u)])
    terms=[f"(((hasDerivAt_id' x0).pow {i}).const_mul {lit(c)})" if i else
           f'(hasDerivAt_const x0 {lit(c)})' for (i,),c in p.items()]
    deriv=terms[0]
    for t in terms[1:]: deriv=f'({deriv}.add {t})'
    domain=f'Set.Icc {lit(a)} {lit(b)}'
    small=f'Set.Icc {lit(l)} {lit(u)}'
    s=['import LeanCAP.Dynamics','namespace GlobalCheck','noncomputable section',
       f'def f (x0 : ℝ) := {expr(p)}',f'def df (x0 : ℝ) := {expr(dp)}',
       'theorem d (x0 : ℝ) : HasDerivAt f (df x0) x0 := by',
       f'  convert {deriv} using 1 <;> simp [f,df] <;> ring',
       f'theorem increasing : StrictMonoOn f ({domain}) := by',
       "  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := df) (convex_Icc _ _)",
       '  · exact fun x _ => (d x).continuousAt.continuousWithinAt',
       '  · exact fun x _ => (d x).hasDerivWithinAt',
       '  · intro x0 hx','    have hl := (interior_subset hx).1','    have hu := (interior_subset hx).2',
       '    unfold df',*['    '+v for v in signs([(a,b)])],'    '+positive(dp,[(a,b)],True),
       f'theorem result : ∃ z ∈ {small}, f z=0 ∧ ∀ y ∈ {domain}, f y=0 → y=z := by',
       f'  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (f := f) (show {lit(l)} ≤ {lit(u)} by norm_num)',
       f'    (show ContinuousOn f ({small}) from fun x _ => (d x).continuousAt.continuousWithinAt)',
       f'    (show (0:ℝ) ∈ Set.Icc (f {lit(l)}) (f {lit(u)}) by norm_num [f])',
       f'  have hzbig : z ∈ {domain} := ⟨by linarith [hz.1], by linarith [hz.2]⟩',
       '  exact ⟨z,hz,e,fun y hy he => increasing.injOn hy hzbig (he.trans e.symm)⟩',
       '#print axioms result','end','end GlobalCheck','']
    return '\n'.join(s),dict(interval=trace[-1],proposals=trace)
