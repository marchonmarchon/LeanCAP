"""Finite coordinate elimination and global projection onto real polynomial zero sets."""
from polynomial1100 import start,finish,read,show,lit,s,memberships,require,q,product
from math import prod


def grid(d):
    keys={'schema','equations'}
    weighted='nominal' in d
    if weighted: keys.update(['nominal','weights'])
    require(set(d)==keys and type(d['equations']) is list and 2<=len(d['equations'])<=5,'expected a square system')
    n=len(d['equations'])
    x=s.symbols('x:'+str(n))
    E=[read(row,x) for row in d['equations']]
    require(all(0<s.total_degree(e,*x)<=5 for e in E),'expected degrees 1-5')
    pivots=[]
    roots=[]
    for j,t in enumerate(x):
        G=s.groebner(E,*(v for v in x if v!=t),t,order='lex',domain='QQ')
        if G.contains(s.Integer(1)):
            pivots=[s.Integer(1)]
            roots=[]
            break
        candidates=[p.as_expr() for p in G.polys if p.as_expr().free_symbols=={t}]
        require(candidates,'no univariate eliminant')
        f=s.Poly(candidates[0],t,domain='QQ').monic()
        rr=f.ground_roots()
        require(sum(rr.values())==f.degree(),'coordinate polynomial must split over rationals')
        pivots.append(f.as_expr())
        roots.append(sorted(rr))
    require(prod(map(len,roots))<=96,'coordinate grid budget exceeded')
    W=memberships(E,pivots,x)
    vec=f'Fin {n} → ℝ'
    args=[f'(x {i})' for i in range(n)]
    L=start()+[f'def system (x : {vec}) : Prop := '+' ∧ '.join(show(e,x,args)+'=0' for e in E)]
    good=[]
    rows=list(product(*roots)) if roots else []
    for row in rows:
        if all(e.xreplace(dict(zip(x,row)))==0 for e in E):good.append(row)
    require(len(good)<=24,'proven point budget')
    for i,row in enumerate(good):
        L.append(f'def z{i} : {vec} := !['+', '.join(map(lit,row))+']')
        L.append(f'theorem ok{i} : system z{i} := by norm_num [system,z{i}]')
    L += [f'theorem cover (x : {vec}) (h : system x) : '+
          (' ∨ '.join(f'x=z{i}' for i in range(len(good))) or 'False')+' := by',
          '  obtain ⟨'+','.join(f'h{i}' for i in range(n))+'⟩ := h']
    for j,p in enumerate(pivots):
        combo=' + '.join(show(v,x,args)+f' * h{i}' for i,v in enumerate(W[j]) if v)
        if not roots:
            L += ['  have contra : (1:ℝ)=0 := by linear_combination '+combo,'  norm_num at contra']
            break
        terms=[f'(x {j}-{lit(a)})^{m}' for a,m in sorted(s.Poly(p,x[j]).ground_roots().items())]
        L += [f'  have fact{j} : '+' * '.join(terms)+' = 0 := by linear_combination '+combo,
              f'  have coord{j} : '+' ∨ '.join(f'x {j} = {lit(a)}' for a in roots[j])+' := by',
              f'    simpa only [mul_eq_zero,sub_eq_zero,or_assoc,'+','.join(f'pow_eq_zero_iff (by decide : ({v}:ℕ) ≠ 0)' for v in set(s.Poly(p,x[j]).ground_roots().values()))+f'] using fact{j}']
    if rows:
        patterns=[('('+'|'.join(f'a{i}_{j}' for j in range(len(rs)))+')') for i,rs in enumerate(roots)]
        L+=['  rcases (show '+' ∧ '.join('('+' ∨ '.join(f'x {i} = {lit(a)}' for a in rs)+')' for i,rs in enumerate(roots))+
            ' from ⟨'+','.join(f'coord{i}' for i in range(n))+'⟩) with ⟨'+','.join(patterns)+'⟩']
    for row in rows:
        names=[f'a{i}_{roots[i].index(v)}' for i,v in enumerate(row)]
        if row in good:
            k=good.index(row)
            L.append(f'  · have he : x=z{k} := by')
            L.append('      funext j; fin_cases j')
            L.extend('      · exact '+v for v in names)
            L.append('    exact '+('Or.inr ('*k)+('Or.inl he' if k<len(good)-1 else 'he')+')'*k)
        else:
            i=next(i for i,e in enumerate(E) if e.xreplace(dict(zip(x,row)))!=0)
            L.append('  · norm_num ['+','.join(names)+f'] at h{i}')
    m=len(good)
    def listed(i):
        return '({'+','.join(f'z{k}' for k in range(i,m))+'} : Set ('+vec+'))' if m else '(∅ : Set ('+vec+'))'
    L += [f'theorem result : {{x | system x}}.encard = {m} := by',
          '  have eq : {x | system x} = '+listed(0)+' := by',
          '    ext x; constructor','    · intro h; simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false] using cover x h']
    if m:
        L += ['    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_setOf_eq]',
              '      rintro ('+'|'.join('rfl' for i in range(m))+')']+[f'      · exact ok{i}' for i in range(m)]+['  rw [eq]']
        for i in range(m-1):
            for j in range(i+1,m):
                k=next(k for k in range(n) if good[i][k]!=good[j][k])
                L+=[f'  have d{i}_{j} : z{i} ≠ z{j} := by',
                    f'    intro e; have u := congrFun e {k}; norm_num [z{i},z{j}] at u']
            L.append(f'  rw [Set.encard_insert_of_notMem (show z{i} ∉ '+listed(i+1)+' by simp ['+
                     ','.join(f'd{i}_{j}' for j in range(i+1,m))+'])]')
        L.append('  rw [Set.encard_singleton] <;> norm_num <;> rfl')
    else:L+=['    · simp','  rw [eq]; simp']
    report=dict(real_equilibria=m,points=[list(map(str,a)) for a in good])
    if weighted:
        require(all(type(d[key]) is list and len(d[key])==n for key in ['nominal','weights']),'cost dimension')
        cost=sum((s.Rational(q(w))*(t-s.Rational(q(b))))**2 for t,b,w in zip(x,d['nominal'],d['weights']))
        require(all(q(w)>0 for w in d['weights']),'positive weights required')
        if good:
            costs=[cost.xreplace(dict(zip(x,z))) for z in good]
            best=[i for i,c in enumerate(costs) if c==min(costs)]
            L += [f'def cost (x : {vec}) : ℝ := '+show(cost,x,args),
                  f'theorem optimal (x : {vec}) (h : system x) : cost z{best[0]} ≤ cost x ∧ (cost x = cost z{best[0]} ↔ ('+
                  ' ∨ '.join(f'x=z{i}' for i in best)+')) := by',
                  '  rcases cover x h with ('+'|'.join('rfl' for _ in good)+')']
            for i in range(m):
                if i not in best:
                    for j in best:
                        k=next(k for k in range(n) if good[i][k]!=good[j][k])
                        L += [('  · ' if j==best[0] else '    ')+f'have ne{j} : z{i} ≠ z{j} := by intro eq; have u := congrFun eq {k}; norm_num [z{i},z{j}] at u']
                    L+=['    simp only ['+','.join(f'ne{j}' for j in best)+'] <;> norm_num [cost,'+','.join(f'z{j}' for j in range(m))+']']
                else:L+=['  · norm_num [cost,'+','.join(f'z{j}' for j in range(m))+']']
            report.update(minimum=str(min(costs)),minimizers=best,gap='0')
        else:report.update(outcome='impossible')
    return finish(L,report)
