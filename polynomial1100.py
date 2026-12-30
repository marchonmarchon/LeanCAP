"""Propose polynomial certificates over QQ. Only replayed Lean statements count."""
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from nonlinear190 import lit, q, require, positive, signs, enclosure, value, expr
import sympy as s


def start():
    return ['import LeanCAP.Dynamics','import Mathlib.Tactic','namespace GlobalCheck',
            'noncomputable section','set_option maxHeartbeats 12000000','set_option maxRecDepth 6000']


def finish(lines,report):
    src='\n'.join(lines+['#print axioms result','end','end GlobalCheck',''])
    require(len(src)<300000,'proof size budget exceeded')
    return src,report


def read(row,x):
    require(type(row) is list and 1<=len(row)<=64,'expected a polynomial')
    p=0
    for term in row:
        require(type(term) is list and len(term)==len(x)+1 and
                all(type(k) is int and k>=0 for k in term[1:]) and sum(term[1:])<=8,'bad exponent vector')
        p+=s.Rational(q(term[0]))*s.prod(a**b for a,b in zip(x,term[1:]))
    return s.expand(p)


def show(p,x,names=None):
    if names is None: names=list(map(str,x))
    return '('+' + '.join(lit(c)+''.join(f'*{v}^{k}' for v,k in zip(names,m) if k)
                          for m,c in s.Poly(p,*x,domain='QQ').terms())+')'


def asdict(p,t):
    return {m:Q(c) for m,c in s.Poly(p,t).terms() if c}


def derivative(p,x,names,derivs,at):
    terms=[]
    for m,c in s.Poly(p,*x).terms():
        a=f'(hasDerivAt_const {at} {lit(c)})'
        for h,k in zip(derivs,m):
            if k: a=f'({a}.mul ({h}.pow {k}))'
        terms.append(a)
    a=terms[0]
    for b in terms[1:]: a=f'({a}.add {b})'
    return a


def linearsolve(equations,unknowns):
    terms=[e for e in equations if e!=0]
    if not terms: return {u:0 for u in unknowns}
    sol=s.linsolve(terms,unknowns)
    if not sol: return None
    return {u:c.subs(dict.fromkeys(unknowns,0),simultaneous=True) if c.free_symbols else c
            for u,c in zip(unknowns,next(iter(sol)))}


def memberships(eqs,goals,x):
    # Search for rational ideal membership witnesses of bounded total degree.
    found={}
    for degree in range(max(s.total_degree(p,*x) for p in eqs),10):
        basis=[[s.prod(m) for j in range(degree-int(s.total_degree(p,*x))+1)
                for m in combinations_with_replacement(x,j)] for p in eqs]
        require(sum(map(len,basis))<=600,'ideal certificate budget exceeded')
        u=s.symbols('a:'+str(sum(map(len,basis))))
        it=iter(u)
        rows=[sum(next(it)*m for m in row) for row in basis]
        combo=sum(a*b for a,b in zip(rows,eqs))
        for i,g in enumerate(goals):
            if i in found or s.total_degree(g,*x)>degree: continue
            sol=linearsolve(s.Poly(combo-g,*x).coeffs(),u)
            if sol is not None: found[i]=[p.xreplace(sol) for p in rows]
        if len(found)==len(goals): return [found[i] for i in range(len(goals))]
    raise ValueError('inconclusive ideal search')


def partition(p,t):
    # Enclose the tails by shifting beyond all roots of the derivatives.
    f=asdict(p,t)
    df=asdict(s.diff(p,t),t)
    B=Q(1)
    for _ in range(45):
        tails=[s.Poly(p.subs(t,sign*(t+s.Rational(B))),t) for sign in (-1,1)]
        if all(all(v*r.TC()>0 for v in r.coeffs()) for r in tails): break
        B*=2
    else: raise ValueError('tail budget')
    cells=[]
    def split(a,b,k):
        require(k<24 and len(cells)<96,'root isolation inconclusive')
        u,v=enclosure(f,[(a,b)])
        l,h=enclosure(df,[(a,b)])
        if u>0 or v<0: cells.append((a,b,0,1 if u>0 else -1))
        elif (l>0 or h<0) and value(f,[a])*value(f,[b])<0:
            cells.append((a,b,1,1 if l>0 else -1))
        else:
            for j in range(2,14):
                c=a+(b-a)/j
                if value(f,[c]): break
            split(a,c,k+1)
            split(c,b,k+1)
    split(-B,B,0)
    return cells,tails,B


def roots_proof(p,t,L):
    cells,tails,B=partition(p,t)
    f=asdict(p,t)
    L.append('def scalar (x0 : ℝ) : ℝ := '+expr(f))
    roots=[]
    for j,(a,b,root,sign) in enumerate(cells):
        box=[(a,b)]
        if not root:
            L += [f'theorem gap{j} (x0 : ℝ) (ha : {lit(a)} ≤ x0) (hb : x0 ≤ {lit(b)}) (e : scalar x0=0) : False := by',
                  '  unfold scalar at e',*['  '+v for v in signs(box)],
                  f'  have hp : 0 < {expr(asdict(sign*p,t))} := by',
                  '    '+positive(asdict(sign*p,t),box,True),'  linarith']
            continue
        roots.append((j,a,b))
        g=sign*p
        dg=asdict(s.diff(g,t),t)
        dom=f'Set.Icc {lit(a)} {lit(b)}'
        D=derivative(g,[t],[],["(hasDerivAt_id' x0)"],'x0')
        L += [f'def g{j} (x0 : ℝ) := {show(g,[t],["x0"])}',
              f'def d{j} (x0 : ℝ) := {expr(dg)}',
              f'theorem root{j} : ∃ z ∈ {dom}, scalar z=0 ∧ ∀ y ∈ {dom}, scalar y=0 → y=z := by',
              f'  have E (x : ℝ) : g{j} x=0 ↔ scalar x=0 := by unfold g{j} scalar; constructor <;> intro h <;> linarith',
              f'  have D (x0 : ℝ) : HasDerivAt g{j} (d{j} x0) x0 := by',
              f'    convert {D} using 1 <;> simp [g{j},d{j}] <;> ring',
              f'  have mono : StrictMonoOn g{j} ({dom}) := by',
              f"    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := d{j}) (convex_Icc _ _)",
              '    · exact fun x _ => (D x).continuousAt.continuousWithinAt',
              '    · exact fun x _ => (D x).hasDerivWithinAt',
              '    · intro x0 hx','      have hl := (interior_subset hx).1','      have hu := (interior_subset hx).2',
              f'      unfold d{j}',*['      '+v for v in signs(box)],'      '+positive(dg,box,True),
              f'  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (f := g{j}) (show {lit(a)} ≤ {lit(b)} by norm_num)',
              f'    (show ContinuousOn g{j} ({dom}) from fun x _ => (D x).continuousAt.continuousWithinAt)',
              f'    (show (0:ℝ) ∈ Set.Icc (g{j} {lit(a)}) (g{j} {lit(b)}) by norm_num [g{j}])',
              '  exact ⟨z,hz,(E _).mp e,fun y hy he => mono.injOn hy hz (((E _).mpr he).trans e.symm)⟩']
    for j,r in enumerate(tails):
        h='x0 ≤ '+lit(-B) if j==0 else lit(B)+' ≤ x0'
        y=('(-x0-' if j==0 else '(x0-')+lit(B)+')'
        sign=1 if r.TC()>0 else -1
        L += [f'theorem tail{j} (x0 : ℝ) (h : {h}) (e : scalar x0=0) : False := by',
              f'  have hy : 0 ≤ {y} := by linarith',
              f'  have hp : 0 < {show(sign*r.as_expr(),[t],[y])} := by positivity',
              '  unfold scalar at e; linarith']
    L.append('theorem cardinal : {x | scalar x=0}.encard = '+str(len(roots))+' := by')
    for j,a,b in roots:
        L += [f'  obtain ⟨z{j},hz{j},e{j},u{j}⟩ := root{j}',
              f'  have l{j} : {lit(a)} < z{j} := lt_of_le_of_ne hz{j}.1 (by intro h; rw [← h] at e{j}; norm_num [scalar] at e{j})',
              f'  have r{j} : z{j} < {lit(b)} := lt_of_le_of_ne hz{j}.2 (by intro h; rw [h] at e{j}; norm_num [scalar] at e{j})']
    zs=['z'+str(j) for j,_,_ in roots]
    def zset(z): return '({'+','.join(z)+'} : Set ℝ)' if z else '(∅ : Set ℝ)'
    L+=['  have eq : {x | scalar x=0} = '+zset(zs)+' := by',
        '    ext x; constructor','    · intro e; change scalar x=0 at e',
        f'      by_cases h : x ≤ {lit(-B)}','      · exact (tail0 x h e).elim']
    for j,(a,b,root,_) in enumerate(cells):
        L += [f'      by_cases h{j} : x ≤ {lit(b)}']
        if root: L.append(f'      · rw [u{j} x ⟨by linarith,h{j}⟩ e]; simp')
        else: L.append(f'      · exact (gap{j} x (by linarith) h{j} e).elim')
    L+=['      exact (tail1 x (by linarith) e).elim']
    if roots:
        L+=['    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_setOf_eq]',
            '      rintro ('+'|'.join('rfl' for _ in roots)+') <;> assumption','  rw [eq]']
        for i,z in enumerate(zs[:-1]):
            distinct=', '.join(f'show {z} ≠ {w} by linarith' for w in zs[i+1:])
            L.append('  rw [Set.encard_insert_of_notMem (show '+z+' ∉ '+zset(zs[i+1:])+' by simp ['+distinct+'])]')
        L.append('  rw [Set.encard_singleton] <;> norm_num <;> rfl')
    else: L+=['    · simp','  rw [eq]; simp']
    return [[str(a),str(b)] for _,a,b in roots]


def count(d):
    require(set(d)=={'schema','equations'} and type(d['equations']) is list and
            2<=len(d['equations'])<=5,'two to five polynomial equations')
    n=len(d['equations'])
    x=s.symbols('x:'+str(n))
    t=s.Symbol('t')
    E=[read(row,x) for row in d['equations']]
    require(all(0<s.total_degree(e,*x)<=5 for e in E),'expected degrees 1-5')
    for k in range(5):
        proj=sum(k**i*a for i,a in enumerate(x))
        G=s.groebner(E+[t-proj],*x,t,order='lex',domain='QQ')
        if not G.is_zero_dimensional: raise ValueError('finite proper ideal required')
        p=G.polys[-1].as_expr()
        lift=[G.reduce(a)[1] for a in x]
        if all(not u.has(*x) for u in lift): break
    else: raise ValueError('no separating projection')
    require(1<=s.degree(p,t)<=10,'projection degree budget')
    goals=[p.subs(t,proj)]+[a-u.subs(t,proj) for a,u in zip(x,lift)]
    W=memberships(E,goals,x)
    reduced=s.Poly(p,t).sqf_part().as_expr()
    L=start()
    intervals=roots_proof(reduced,t,L)
    vec=f'Fin {n} → ℝ'
    at=[f'(x {i})' for i in range(n)]
    L += [f'def system (x : {vec}) : Prop := '+' ∧ '.join(show(e,x,at)+'=0' for e in E),
          f'def project (x : {vec}) : ℝ := '+show(proj,x,at),
          f'def lift (t : ℝ) : {vec} := !['+', '.join(show(v,[t]) for v in lift)+']',
          f'theorem forward (x : {vec}) (h : system x) : scalar (project x)=0 ∧ x=lift (project x) := by',
          '  obtain ⟨'+','.join('h'+str(i) for i in range(n))+'⟩ := h']
    for i,g in enumerate(goals):
        combo=' + '.join(show(v,x,at)+f' * h{m}' for m,v in enumerate(W[i]) if v)
        L+=['  have e'+str(i)+' : '+show(g,x,at)+'=0 := by',
            '    linear_combination '+combo if combo else '    ring']
    mult=max(m for _,m in s.factor_list(p,t)[1])
    quot=s.exquo(reduced**mult,p,t)
    L+=['  constructor',f'  · apply (pow_eq_zero_iff (by decide : ({mult}:ℕ) ≠ 0)).mp',
        '    unfold scalar project','    linear_combination '+show(quot.subs(t,proj),x,at)+' * e0',
        '  · funext j; fin_cases j']
    for i in range(n):
        L += [f'    · change x {i} = '+show(lift[i],[t],['(project x)']),
              f'      unfold project; linear_combination e{i+1}']
    L+=['theorem back (t : ℝ) (h : scalar t=0) : system (lift t) ∧ project (lift t)=t := by',
        '  unfold scalar at h','  constructor','  · unfold system',
        '    refine ⟨'+','.join('?_ ' for _ in E)+'⟩']
    for i,e in enumerate(E+[proj-t]):
        a=s.expand(e.xreplace(dict(zip(x,lift))))
        q=s.exquo(a,reduced,t)
        indent='    ' if i<n else '  '
        L += [indent+'· change '+show(a,[t])+' = 0' if False else
              indent+'· '+('change '+show(e,x,[show(u,[t]) for u in lift])+' = 0' if i<n else
                            'change '+show(proj,x,[show(u,[t]) for u in lift])+' = t'),
              indent+'  linear_combination '+show(q,[t])+' * h']
    L += ['theorem result : {x | system x}.encard = '+str(len(intervals))+' := by',
          "  have e : {x | system x} = lift '' {t | scalar t=0} := by",
          '    ext x; constructor','    · intro h; exact ⟨project x,(forward x h).1,(forward x h).2.symm⟩',
          '    · rintro ⟨t,h,rfl⟩; exact (back t h).1',
          '  have inj : Set.InjOn lift {t | scalar t=0} := by',
          '    intro a ha b hb he; exact (back a ha).2.symm.trans ((congrArg project he).trans (back b hb).2)',
          '  rw [e,inj.encard_image,cardinal]']
    return finish(L,dict(real_equilibria=len(intervals),projection=str(proj),
                        polynomial=str(reduced),isolators=intervals,coordinates=list(map(str,lift))))
