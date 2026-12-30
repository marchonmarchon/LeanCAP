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
    """Exact integer Bernstein coefficients, with one common positive scale per cell."""
    from math import comb,factorial
    poly=s.Poly(p,t,domain='QQ')
    n=poly.degree()
    require(1<=n<=10,'degree outside isolation budget')
    scale,integral=poly.clear_denoms(convert=True)
    raw=list(reversed(list(map(int,integral.all_coeffs()))))
    def shift(a):
        return [sum(raw[i]*comb(i,j)*a**(i-j) for i in range(j,n+1)) for j in range(n+1)]
    B=1
    for _ in range(45):
        left,right=shift(-B),shift(B)
        if left[0] and right[0] and all(v*((-1)**(n-j))*raw[n]>=0 for j,v in enumerate(left)) and all(v*raw[n]>=0 for v in right):break
        B*=2
    else: raise ValueError('tail budget')
    def tail(row,sign):
        return s.Poly.from_list([s.Rational(v*sign**i,scale)
                                for i,v in enumerate(row)][::-1],t,domain='QQ')
    tails=[tail(left,-1),tail(right,1)]
    a=[v*(2*B)**i*factorial(i)*factorial(n-i) for i,v in enumerate(left)]
    initial=[sum(comb(i,j)*a[j] for j in range(i+1)) for i in range(n+1)]
    cells=[]
    def split(l,h,b,k):
        require(k<24 and len(cells)<96,'root isolation inconclusive')
        if min(b)>0 or max(b)<0:
            cells.append((l,h,0,1 if b[0]>0 else -1))
            return
        if b[0]*b[-1]<0 and (all(x<y for x,y in zip(b,b[1:])) or all(x>y for x,y in zip(b,b[1:]))):
            cells.append((l,h,1,1 if b[-1]>0 else -1))
            return
        for j in range(2,n+3):
            row=b
            lo,hi=[],[]
            for d in range(n,-1,-1):
                lo.append(row[0]*j**d)
                hi.append(row[-1]*j**d)
                row=[(j-1)*x+y for x,y in zip(row,row[1:])]
            if lo[-1]:break
        require(lo[-1]!=0,'subdivision endpoint unresolved')
        c=l+(h-l)/j
        split(l,c,lo,k+1)
        split(c,h,hi[::-1],k+1)
    split(Q(-B),Q(B),initial,0)
    return cells,tails,Q(B)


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
        L += [indent+'· '+('change '+show(e,x,[show(u,[t]) for u in lift])+' = 0' if i<n else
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

def orbit(d):
    require(set(d)=={'schema','field','curve','frequency'} and type(d['field']) is list and
            2<=len(d['field'])<=8 and type(d['curve']) is list and
            len(d['curve'])==len(d['field']),'invalid curve or field dimension')
    n=len(d['field'])
    w=s.Rational(q(d['frequency']))
    require(w>0,'frequency must be positive')
    xy=s.symbols('u v')
    u,v=xy
    x=s.symbols('x:'+str(n))
    curve=[read(row,xy) for row in d['curve']]
    field=[read(row,x) for row in d['field']]
    diff=[c.subs({u:1,v:0})-c.subs({u:-1,v:0}) for c in curve]
    require(any(diff),'need distinct antipodal samples')
    j=next(i for i,c in enumerate(diff) if c)
    L=start()+['open Real']
    args=' '.join(map(str,x))
    formulas=[]
    for i,(c,f) in enumerate(zip(curve,field)):
        tangent=w*(u*s.diff(c,v)-v*s.diff(c,u))
        residual=tangent-f.xreplace(dict(zip(x,curve)))
        h,rem=s.div(residual,u**2+v**2-1,u,v)
        require(not rem,'field fails exact circle identity')
        rhs=' '.join(f'(c{k} u v)' for k in range(n))
        L += [f'def c{i} (u v : ℝ) := '+show(c,xy),
              f'def f{i} ({args} : ℝ) := '+show(f,x)]
        formulas.append((tangent,h))
    for i,(c,(tangent,h)) in enumerate(zip(curve,formulas)):
        D=derivative(c,xy,[],['du','dv'],'t')
        L += [f'theorem tangent{i} (U V : ℝ → ℝ) (t : ℝ) (du : HasDerivAt U (-{lit(w)}*V t) t)',
              f'    (dv : HasDerivAt V ({lit(w)}*U t) t) (e : U t^2+V t^2=1) :',
              f'    HasDerivAt (fun z => c{i} (U z) (V z)) (f{i} '+rhs.replace(' u v',' (U t) (V t)')+') t := by',
              f'  have ht : HasDerivAt (fun z => c{i} (U z) (V z)) '+show(tangent,xy,['(U t)','(V t)'])+' t := by',
              f'    unfold c{i}; convert {D} using 1 <;> (try simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply]) <;> ring',
              '  have eq : '+show(tangent,xy,['(U t)','(V t)'])+f' = f{i} '+rhs.replace(' u v',' (U t) (V t)')+' := by',
              f'    unfold f{i} '+' '.join(f'c{k}' for k in range(n) if field[i].has(x[k])) if field[i].free_symbols else f'    unfold f{i}',
              '    linear_combination '+show(h,xy,['(U t)','(V t)'])+' * e',
              '  rw [← eq]; exact ht']
    funcs=' '.join('X'+str(i) for i in range(n))
    applied=' '.join(f'(X{i} t)' for i in range(n))
    L += [f'theorem result : ∃ T : ℝ, 0<T ∧ T*{lit(w)}=2*π ∧',
          f'    ∃ {funcs} : ℝ → ℝ, X{j} 0 ≠ X{j} (T/2) ∧',
          '    '+' ∧ '.join(f'Function.Periodic X{i} T' for i in range(n))+' ∧',
          '    ∀ t, '+' ∧ '.join(f'HasDerivAt X{i} (f{i} {applied}) t' for i in range(n))+' := by',
          f'  let T := 2*π/{lit(w)}',
          f'  let U := fun t : ℝ => cos (t*{lit(w)})',
          f'  let V := fun t : ℝ => sin (t*{lit(w)})',
          f"  have hp : 0 < {lit(w)} := by norm_num",
          f"  have hT : T*{lit(w)} = 2*π := div_mul_cancel₀ _ hp.ne'",
          '  have pu : Function.Periodic U T := by intro t; unfold U; rw [add_mul,hT,cos_add_two_pi]',
          '  have pv : Function.Periodic V T := by intro t; unfold V; rw [add_mul,hT,sin_add_two_pi]',
          '  refine ⟨T,by unfold T; positivity,hT,'+','.join(f'fun t => c{i} (U t) (V t)' for i in range(n))+',?_, '+', '.join(['?_']*(n+1))+'⟩',
          f'  · have half : T/2*{lit(w)}=π := by linarith',
          f'    dsimp only; unfold U V; rw [half]; norm_num [c{j}]',
          *['  · intro t; dsimp only; rw [pu t,pv t]' for _ in range(n)],
          '  · intro t',
          f"    have d := (hasDerivAt_id' t).mul_const {lit(w)}",
          f'    have a : HasDerivAt U (-{lit(w)}*V t) t := by',
          f'      convert (Real.hasDerivAt_cos (t*{lit(w)})).comp t d using 1 <;> simp [U,V,Function.comp_def] <;> ring',
          f'    have b : HasDerivAt V ({lit(w)}*U t) t := by',
          f'      convert (Real.hasDerivAt_sin (t*{lit(w)})).comp t d using 1 <;> simp [U,V,Function.comp_def] <;> ring',
          '    have e : U t^2+V t^2=1 := Real.cos_sq_add_sin_sq _',
          '    exact ⟨'+','.join(f'tangent{i} U V t a b e' for i in range(n))+'⟩']
    return finish(L,dict(dimension=n,period_pi=str(2/w),witness_coordinate=j))

def detect(d):
    require(set(d) in ({'schema','field'},{'schema','field','branch'}) and type(d['field']) is list
            and len(d['field'])==2,'expected planar polynomial field')
    x,y,p=s.symbols('x y p')
    xy=(x,y)
    z=(x,y,p)
    F=[read(row,z) for row in d['field']]
    if 'branch' in d:
        require(type(d['branch']) is list and len(d['branch'])==2,'invalid branch')
        C=[read(row,[p]) for row in d['branch']]
    elif all(f.subs({x:0,y:0})==0 for f in F): C=[s.Integer(0)]*2
    else:
        branches=[(a,b) for a,b in s.solve(F,xy) if a.is_polynomial(p) and b.is_polynomial(p)
                  and all(c.is_rational for g in (a,b) for c in s.Poly(g,p).coeffs())]
        require(len(branches)==1,'provide a polynomial equilibrium branch')
        C=branches[0]
    require(all(s.expand(f.subs(dict(zip(xy,C))))==0 for f in F),'branch residual')
    J=s.Matrix(F).jacobian(xy).subs(dict(zip(xy,C))).applyfunc(s.expand)
    tr=s.expand(J.trace()/2)
    gap=s.expand(J.det()-tr**2)
    require(tr.has(p),'no isolated crossing')
    roots=sorted(s.Poly(tr,p).ground_roots())
    valid=[k for k in roots if gap.subs(p,k)>0 and s.diff(tr,p).subs(p,k)!=0]
    require(valid,'no transverse rational crossing found')
    k=valid[0]
    rate=s.diff(tr,p).subs(p,k)
    a,b,c,_=list(J.subs(p,k))
    # Quadratic invariant for the critical linearization, oriented positive.
    H2=s.sign(c)*(c*x**2-2*a*x*y-b*y**2)
    critical=[s.expand(f.subs({p:k,x:x+C[0].subs(p,k),y:y+C[1].subs(p,k)})) for f in F]
    def lie(h):return s.expand(sum(s.diff(h,i)*f for i,f in zip(xy,critical)))
    H=H2
    for degree in (3,4):
        vars=s.symbols('a:'+str(degree+2))
        K=H+sum(vars[i]*x**i*y**(degree-i) for i in range(degree+1))
        rho=vars[-1] if degree==4 else 0
        rem=s.Poly(lie(K)-rho*H2**2,x,y)
        sol=linearsolve([v for m,v in rem.terms() if sum(m)==degree],vars)
        require(sol is not None,'focus calculation inconclusive')
        H=s.expand(K.subs(sol))
    beta=sol[vars[-1]]
    require(beta!=0,'degenerate quartic focus coefficient')
    L=start()+['open Filter Topology']
    for i in range(2):
        L += [f'def f{i} (x y p : ℝ) := '+show(F[i],z),f'def c{i} (p : ℝ) := '+show(C[i],[p])]
    L += ['theorem center (p : ℝ) : f0 (c0 p) (c1 p) p=0 ∧ f1 (c0 p) (c1 p) p=0 := by',
          '  constructor <;> norm_num [f0,f1,c0,c1] <;> ring',
          'def mu (p : ℝ) := '+show(tr,[p]),'def gap (p : ℝ) := '+show(gap,[p])]
    for i,g in enumerate(J): L.append(f'def j{i} (p : ℝ) := '+show(g,[p]))
    for i,f in enumerate(F):
        du="((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (c0 p)"
        dv="((hasDerivAt_id' (0:ℝ)).mul_const v).const_add (c1 p)"
        D=derivative(f,z,[],['('+du+')','('+dv+')','(hasDerivAt_const (0:ℝ) p)'],'(0:ℝ)')
        L += [f'theorem linear{i} (p u v : ℝ) : HasDerivAt (fun t => f{i} (c0 p+t*u) (c1 p+t*v) p)',
              f'    (j{2*i} p*u+j{2*i+1} p*v) 0 := by',
              f'  unfold f{i}; convert {D} using 1 <;> simp [c0,c1,j{2*i},j{2*i+1}] <;> ring']
    D=derivative(tr,[p],[],["(hasDerivAt_id' "+lit(k)+")"],lit(k))
    L += [f'theorem crossing : mu {lit(k)}=0 ∧ 0<gap {lit(k)} ∧ HasDerivAt mu {lit(rate)} {lit(k)} ∧ {lit(rate)}≠0 := by',
          '  refine ⟨by norm_num [mu],by norm_num [gap],?_,by norm_num⟩',
          f'  unfold mu; convert {D} using 1 <;> norm_num <;> ring',
          f'theorem neighborhood : ∀ᶠ p in nhds {lit(k)}, 0 < gap p := by',
          '  have h : Continuous gap := by unfold gap; fun_prop',
          '  exact h.continuousAt.eventually (lt_mem_nhds crossing.2.1)',
          'theorem eigen (p : ℝ) (h : 0 < gap p) (z : ℂ) :',
          '    LeanCAP.Spectral.det2 (j0 p) (j1 p) (j2 p) (j3 p) z=0 ↔',
          '    z=↑(mu p)+↑(Real.sqrt (gap p))*Complex.I ∨ z=↑(mu p)-↑(Real.sqrt (gap p))*Complex.I := by',
          '  have e : (↑(Real.sqrt (gap p)):ℂ)^2 = ↑(gap p) := by exact_mod_cast Real.sq_sqrt h.le',
          '  rw [show LeanCAP.Spectral.det2 (j0 p) (j1 p) (j2 p) (j3 p) z =',
          '      (z-(↑(mu p)+↑(Real.sqrt (gap p))*Complex.I))*(z-(↑(mu p)-↑(Real.sqrt (gap p))*Complex.I)) by',
          '    unfold LeanCAP.Spectral.det2',
          '    generalize (↑(Real.sqrt (gap p)):ℂ) = w at *',
          '    simp only [j0,j1,j2,j3,mu,gap] at e ⊢',
          '    push_cast at e ⊢',
          '    linear_combination w^2 * Complex.I_sq - e]',
          '  simp [mul_eq_zero,sub_eq_zero]']
    t=s.Symbol('r')
    remainder=s.cancel((lie(H)-beta*H2**2).subs({x:t*x,y:t*y})/t**5)
    L += ['def energy (x y : ℝ) := '+show(H,xy),'def quad (x y : ℝ) := '+show(H2,xy),
          'def rest (x y r : ℝ) := '+show(remainder,[x,y,t]),
          'theorem definite (x y : ℝ) (h : x≠0 ∨ y≠0) : 0 < quad x y := by',
          '  unfold quad',
          f'  have e : 0 < {lit(abs(c))}*(x-{lit(a/c)}*y)^2+{lit(J.det().subs(p,k)/abs(c))}*y^2 := by',
          '    by_cases hy : y=0','    · have hx : x≠0 := h.resolve_right (not_not.mpr hy)',
          '      rw [hy]; simp only [mul_zero,sub_zero]; positivity','    · positivity',
          '  linarith',
          'theorem result (x y r : ℝ) :',
          '    HasDerivAt (fun t => energy',
          f'      (r*x+t*f0 (c0 {lit(k)}+r*x) (c1 {lit(k)}+r*y) {lit(k)})',
          f'      (r*y+t*f1 (c0 {lit(k)}+r*x) (c1 {lit(k)}+r*y) {lit(k)}))',
          f'      ({lit(beta)}*r^4*quad x y^2+r^5*rest x y r) 0 ∧ {lit(beta)} ≠ 0 := by',
          '  refine ⟨?_,by norm_num⟩']
    W=[f"(((hasDerivAt_id' (0:ℝ)).mul_const (f{i} (c0 {lit(k)}+r*x) (c1 {lit(k)}+r*y) {lit(k)})).const_add (r*{v}))" for i,v in enumerate(xy)]
    D=derivative(H,xy,[],W,'(0:ℝ)')
    L += [f'  unfold energy; convert {D} using 1 <;> simp [f0,f1,c0,c1,quad,rest] <;> ring']
    return finish(L,dict(critical=str(k),crossing_rate=str(rate),frequency_squared=str(gap.subs(p,k)),
                         quartic_focus=str(beta),status_detail='local spectral and focus tests'))
