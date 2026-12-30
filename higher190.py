"""Global counts on triangular polynomial systems and exact Jordan certificates."""
from nonlinear190 import q, lit, poly, expr, value
from audit170 import require


def count(d):
    require(set(d)=={'schema','scalar','graph'},'invalid triangular system')
    coeff=d['scalar']
    require(type(coeff) is list and 2<=len(coeff)<=9,'expected degree 1 through 8')
    coeff=list(map(q,coeff))
    require(coeff[-1]!=0,'zero leading coefficient')
    import sympy as s
    t=s.Symbol('t')
    p=s.Poly(sum(v*t**i for i,v in enumerate(coeff)),t,domain='QQ')
    roots=p.ground_roots()
    require(sum(roots.values())==p.degree(),'scalar polynomial must split over the rationals')
    roots=dict(sorted(roots.items()))
    graph=d['graph']
    require(type(graph) is list and 2<=len(graph)<=7,'expected 3 to 8 states')
    rows=[poly(raw,i+1) for i,raw in enumerate(graph)]
    n=len(rows)+1
    points=[]
    for a in roots:
        pt=[a]
        for row in rows: pt.append(value(row,pt))
        points.append(list(map(str,pt)))
    L=['import LeanCAP.Elimination','import Mathlib.Tactic','namespace GlobalCheck',
       'noncomputable section','set_option maxHeartbeats 4000000',
       'def scalar (x0 : ℝ) : ℝ := '+expr({(i,):a for i,a in enumerate(coeff)}),
       'theorem factor (x : ℝ) : scalar x = '+lit(coeff[-1])+
       ''.join(f'*(x-{lit(a)})^{m}' for a,m in roots.items())+' := by unfold scalar; ring']
    for i,row in enumerate(rows,1):
        L.append(f'def f{i} ('+' '.join(f'x{j}' for j in range(i))+' : ℝ) : ℝ := '+expr(row))
    calls=['t']
    for i in range(1,n):
        L.append('def u'+str(i)+' (t : ℝ) := f'+str(i)+' '+' '.join(calls))
        calls.append(f'(u{i} t)')
    L.append(f'def lift (t : ℝ) : Fin {n} → ℝ := !['+', '.join(calls)+']')
    L.append(f'def system (x : Fin {n} → ℝ) : Prop := scalar (x 0) = 0 ∧ '+
             ' ∧ '.join(f'x {i} = f{i} '+' '.join(f'(x {j})' for j in range(i)) for i in range(1,n)))
    L+=['theorem section_eq (t : ℝ) : lift t 0 = t := by rfl',
        f'theorem exact_eq (x : Fin {n} → ℝ) : system x ↔ scalar (x 0)=0 ∧ x=lift (x 0) := by',
        '  constructor','  · intro h','    obtain ⟨'+', '.join(f'h{i}' for i in range(n))+'⟩ := h',
        '    refine ⟨h0,?_⟩']
    for i in range(1,n):
        if i>1: L.append('    rw ['+', '.join(f'h{j}' for j in range(1,i))+f'] at h{i}')
    L+=['    funext j','    fin_cases j','    · rfl']+[f'    · exact h{i}' for i in range(1,n)]
    L+=['  · rintro ⟨h,e⟩','    unfold system','    refine ⟨h,?_⟩','    rw [e]',
        '    exact ⟨'+', '.join(['rfl']*(n-1))+'⟩']
    L+=['theorem result : {x | system x}.encard = '+str(len(roots))+' := by',
        '  have e : {x | system x} = lift \'\' {x | scalar x = 0} := by',
        '    ext x; constructor','    · intro h','      obtain ⟨a,b⟩ := (exact_eq x).mp h',
        '      exact ⟨x 0,a,b.symm⟩','    · rintro ⟨t,h,rfl⟩',
        '      exact (exact_eq _).mpr ⟨h,rfl⟩',
        f'  have inj : Function.Injective lift := Function.LeftInverse.injective (g:=fun x : Fin {n} → ℝ => x 0) section_eq',
        '  rw [e,inj.encard_image]',
        '  have z : {x | scalar x=0} = ({'+', '.join(lit(a) for a in roots)+'} : Set ℝ) := by',
        '    ext x','    simp only [Set.mem_setOf_eq, factor, Set.mem_insert_iff, Set.mem_singleton_iff]',
        '    simp only [mul_eq_zero, sub_eq_zero, pow_eq_zero_iff (by decide : (1:ℕ) ≠ 0)'+''.join(f', pow_eq_zero_iff (by decide : ({m}:ℕ) ≠ 0)' for m in set(roots.values()))+'] <;> norm_num <;> tauto','  rw [z]']
    rr=list(roots)
    for j,x in enumerate(rr[:-1]):
        tail='{'+', '.join(lit(a) for a in rr[j+1:])+'}'
        L.append('  rw [Set.encard_insert_of_notMem (show '+lit(x)+' ∉ ('+tail+' : Set ℝ) by norm_num)]')
    L+=['  rw [Set.encard_singleton] <;> norm_num <;> rfl',
        '#print axioms result','end','end GlobalCheck','']
    return '\n'.join(L),dict(real_equilibria=len(roots),points=points)


def spectrum(d):
    import sympy as s
    require(set(d)=={'schema','matrix'},'invalid Jordan input')
    rows=d['matrix']
    require(type(rows) is list and 2<=len(rows)<=5 and
            all(type(row) is list and len(row)==len(rows) for row in rows),'square dimension 2 to 5')
    n=len(rows)
    A=s.Matrix([[q(x) for x in row] for row in rows])
    require(all(r.is_rational for z in A.eigenvals() for r in z.as_real_imag()),
            'spectrum must split over Gaussian rationals')
    P,J=A.jordan_form()
    B=P.inv()
    def zlit(z):
        a,b=s.expand_complex(z).as_real_imag()
        require(a.is_rational and b.is_rational,'unsupported Jordan basis')
        return f'(({a}:ℂ)+({b}:ℂ)*Complex.I)'
    def mat(m):
        return 'Matrix.of !['+', '.join('!['+', '.join(zlit(z) for z in row)+']' for row in m.tolist())+']'
    L=['import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic','import Mathlib.Analysis.Complex.Basic',
       'import Mathlib.Tactic','open Polynomial Matrix','namespace GlobalCheck','noncomputable section',
       'set_option maxHeartbeats 8000000']
    for key,m in [('A',A),('P',P),('B',B),('J',J)]:
        L.append(f'def {key} : Matrix (Fin {n}) (Fin {n}) ℂ := '+mat(m))
    for key,goal in [('leftInv','B * P = 1'),('rightInv','P * B = 1'),('chain','A * P = P * J')]:
        L.extend([f'theorem {key} : {goal} := by',
                  '  apply Matrix.ext; intro i j','  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>',
                  '    norm_num [A,B,P,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Complex.mul_re,Complex.mul_im]'])
    L+=['theorem triangular : J.BlockTriangular id := by',
        '  intro i j h','  fin_cases i <;> fin_cases j <;> norm_num [J] at *',
        'theorem similar : A.charpoly = J.charpoly := by',
        '  calc','    A.charpoly = (A * P * B).charpoly := by rw [mul_assoc,rightInv,mul_one]',
        '    _ = (B * (A * P)).charpoly := Matrix.charpoly_mul_comm _ _',
        '    _ = J.charpoly := by rw [chain,← mul_assoc,leftInv,one_mul]']
    diag=list(J.diagonal())
    factors=' * '.join(f'(X - C {zlit(z)})' for z in diag)
    L+=[f'theorem result : A.charpoly = {factors} := by',
        '  rw [similar,Matrix.charpoly_of_upperTriangular J triangular]',
        '  simp [Fin.prod_univ_succ,J,mul_assoc]']
    data=[]
    for k,z in enumerate(dict.fromkeys(diag)):
        m=diag.count(z)
        starts=[i for i in range(n) if diag[i]==z and (i==0 or J[i-1,i]==0)]
        component='re' if s.expand_complex(s.prod(z-w for w in diag if w!=z)).as_real_imag()[0] else 'im'
        co=' * '.join(f'(X - C {zlit(w)})' for w in diag if w!=z) or '(1 : Polynomial ℂ)'
        L += [f'theorem multiplicity{k} : A.charpoly = (X-C {zlit(z)})^{m} * ({co}) ∧',
              f'    Polynomial.eval {zlit(z)} ({co}) ≠ 0 := by',
              '  constructor','  · rw [result]; ring',
              '  · simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]',
              '    intro h',f'    have r := congrArg Complex.{component} h','    norm_num [Complex.mul_re,Complex.mul_im] at r']
        # A coordinate description of the eigenspace in the verified basis.
        forced=[i for i in range(n) if i not in starts]
        cond=' ∧ '.join(f'v {i}=0' for i in forced) or 'True'
        L += [f'theorem space{k} (v : Fin {n} → ℂ) :',
              f'    (∀ i, (∑ j, J i j * v j) = {zlit(z)} * v i) ↔ ({cond}) := by',
              '  constructor','  · intro h']
        for i in reversed(range(n)):
            if i not in forced: continue
            j=i-1 if diag[i]==z else i
            L += [f'    have e{i} : v {i} = 0 := by',f'      have r := h {j}']
            if diag[i]!=z:
                L += [f'      have nz : {zlit(diag[i])} - {zlit(z)} ≠ 0 := by',
                      '        intro eq','        have u := congrArg Complex.'+('re' if (diag[i]-z).as_real_imag()[0] else 'im')+' eq','        norm_num at u',
                      '      apply (mul_eq_zero.mp (show ('+zlit(diag[i])+' - '+zlit(z)+') * v '+str(i)+' = 0 from ?_)).resolve_left nz']
            simpl=', e'+str(i+1) if i+1<n and J[i,i+1] and diag[i]!=z else ''
            if diag[i]==z:
                L.append('      simpa [J,Fin.sum_univ_succ,add_comm] using r')
            else:
                L += ['      rw [sub_mul, sub_eq_zero]', '      simpa [J,Fin.sum_univ_succ'+simpl+'] using r']
        L.append('    exact '+('⟨'+','.join(f'e{i}' for i in forced)+'⟩' if len(forced)>1 else f'e{forced[0]}' if forced else 'trivial'))
        L.append('  · intro h i')
        if len(forced)>1: L.append('    obtain ⟨'+','.join(f'e{i}' for i in forced)+'⟩ := h')
        if len(forced)==1: L.append(f'    have e{forced[0]} := h')
        L.append('    fin_cases i <;> simp [J,Fin.sum_univ_succ'+''.join(f', e{i}' for i in forced)+']')
        data.append(dict(real=str(z.as_real_imag()[0]),imag=str(z.as_real_imag()[1]),
                         algebraic=m,geometric=len(starts),free=starts))
    L+=['#print axioms result','end','end GlobalCheck','']
    return '\n'.join(L),{'roots':data}
