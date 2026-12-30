"""Exact global projection onto simultaneous polynomial inequalities with a rational witness."""
from itertools import combinations,product
from polynomial1100 import s,read,show,require,q,lit,start,finish


def project(d):
    require(set(d)=={'schema','nominal','weights','constraints','witness'},'bad projection schema')
    n=len(d['nominal'])
    require(1<=n<=8 and all(type(d[a]) is list and len(d[a])==n
            for a in ('nominal','weights','witness')),'projection dimensions')
    x=s.symbols('x:'+str(n))
    def vec(key):return [s.Rational(q(v)) for v in d[key]]
    nominal,weights,point=map(vec,['nominal','weights','witness'])
    require(all(v>0 for v in weights),'positive weights required')
    require(type(d['constraints']) is list and 1<=len(d['constraints'])<=10,'1 to 10 constraints')
    guards=[read(row,x) for row in d['constraints']]
    subs=dict(zip(x,point))
    values=[g.xreplace(subs) for g in guards]
    require(min(values)>=0,'infeasible witness')
    cost=s.expand(sum((w*(t-v))**2 for w,t,v in zip(weights,x,nominal)))
    optimum=cost.xreplace(subs)
    grad=lambda g:s.Matrix([s.diff(g,t).xreplace(subs) for t in x])
    active=[i for i,v in enumerate(values) if not v]
    # Require a positive multiple of the squared displacement in the residual.
    for k in range(min(n,len(active))+1):
        for basis in combinations(active,k):
            if k:
                M=s.Matrix.hstack(*(grad(guards[i]) for i in basis))
                if M.rank()!=k:continue
                sol=s.linsolve((M,grad(cost)))
                if not sol:continue
                lam=next(iter(sol))
                if min(lam)<0:continue
            elif any(grad(cost)):continue
            else:lam=()
            delta=s.expand(cost-optimum-sum(a*guards[i] for a,i in zip(lam,basis)))
            for eps in [s.Rational(1,2**j) for j in range(13)]:
                R=s.Poly(s.expand(delta.xreplace({u:u+v for u,v in subs.items()})-eps*sum(t**2 for t in x)),*x)
                if all(c>=0 and all(j%2==0 for j in powers) for powers,c in R.terms()):
                    return prove(x,point,guards,cost,optimum,eps,R,basis,lam)
    raise ValueError('inconclusive dual certificate')


def prove(x,point,guards,cost,optimum,eps,R,basis,lam):
    args=' '.join(map(str,x))
    names=[f'({v}-{lit(c)})' for v,c in zip(x,point)]
    at=' '.join(map(lit,point))
    decl='('+args+' : ℝ)'
    conj=' ∧ '.join('0 ≤ '+show(g,x) for g in guards)
    sq=' + '.join(v+'^2' for v in names)
    terms=[lit(a)+'*'+show(guards[i],x) for a,i in zip(lam,basis) if a]
    if not R.is_zero: terms.append(show(R.as_expr(),x,names))
    L=start()+[f'def fits {decl} := '+conj,f'def cost {decl} := '+show(cost,x),
        f'theorem witness : fits {at} ∧ cost {at} = {lit(optimum)} := by norm_num [fits,cost]',
        f'theorem growth {decl} (h : fits {args}) :',
        f'    {lit(eps)}*({sq}) ≤ cost {args}-{lit(optimum)} := by',
        '  unfold fits at h; unfold cost']
    if len(guards)>1:L.append('  obtain ⟨'+','.join(f'h{i}' for i in range(len(guards)))+'⟩ := h')
    if terms:
        for i in basis:
            L.append(f'  have b{i} : 0 ≤ '+show(guards[i],x)+' := '+(f'h{i}' if len(guards)>1 else 'h'))
        L+=['  have cert : 0 ≤ '+' + '.join(terms)+' := by positivity',
            '  linarith only [cert]']
    else:L+=['  apply le_of_eq; ring']
    L+= [f'theorem result {decl} (h : fits {args}) : {lit(optimum)} ≤ cost {args} ∧',
         f'    (cost {args} = {lit(optimum)} → '+' ∧ '.join(f'{v}={lit(c)}' for v,c in zip(x,point))+') := by',
         f'  have b := growth {args} h',
         f'  have w : 0 ≤ {lit(eps)}*({sq}) := by positivity',
         '  refine ⟨by linarith,?_⟩; intro eq']
    for i,v in enumerate(names):L.append(f'  have s{i} := sq_nonneg {v}')
    if len(x)>1:L.append('  refine ⟨'+','.join('?_ ' for _ in x)+'⟩')
    for v in names:
        L.append(f'  · have z : {v}^2 = 0 := by linarith')
        L.append('    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp z)')
    return finish(L,dict(minimum=str(optimum),unique_optimum=True,growth=str(eps),gap='0',
                         multipliers={str(i):str(a) for i,a in zip(basis,lam)}))
