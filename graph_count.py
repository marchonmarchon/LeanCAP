"""Degree-saturation certificates for polynomial solution graphs.
SymPy proposes identities only. Lean proves graph equivalence, differential
identities, all memberships, distinctness and the global upper bound.
"""
from cap10 import parse, evaluate, require, vec


def reduce_graph(model, *, details=False):
    import sympy as sp
    names,rows,_ = parse(model)
    if len(rows)>8:
        return None
    xs = sp.symbols(f't0:{len(names)}')
    env = dict(zip(names,xs))
    env[None] = sp.Integer
    polys = [sp.Poly(xs[0],xs[0],domain=sp.QQ)]
    equations=[evaluate(e,env,sp.exp) for e,_ in rows]
    if not all(f.is_polynomial(*xs) for f in equations):
        return None
    triangular=True
    for i in range(1,len(xs)):
        # Project the rational row span onto monomials involving unsolved
        # coordinates. A unit vector for x_i leaves a polynomial in x_0.
        data=[sp.Poly(f,*xs,domain=sp.QQ).as_dict() for f in equations]
        target=tuple(int(j==i) for j in range(len(xs)))
        mons=sorted({k for row in data for k in row if any(k[1:])}|{target})
        mat=sp.Matrix([[row.get(k,0) for row in data] for k in mons])
        triangular &= bool(data[i-1].get(target,0)) and all(
            k==target or k not in data[i-1] for k in mons)
        rhs=sp.Matrix([int(k==target) for k in mons])
        try:
            coef,params=mat.gauss_jordan_solve(rhs)
        except ValueError:
            return None
        coef=coef.subs({q:0 for q in params})
        v=sp.Poly(xs[i]-sum(b*f for b,f in zip(coef,equations)),xs[0],domain=sp.QQ)
        if v.degree()>32:
            return None
        polys.append(v)
        equations=[f.subs(xs[i],v.as_expr()) for f in equations]
    return (polys,triangular) if details else polys


def degree_proof(c):
    from counting import expression,rat
    reduction = reduce_graph(c['model'],details=True)
    require(reduction is not None,'count unresolved. Need a polynomial graph in coordinate order')
    ps,triangular = reduction
    g=ps[-1]
    n=len(ps)-1
    m=len(c['folds'])
    require(1 <= g.degree() <= 9 and g.degree()==m+1,
            'count unresolved. Need one distinct certified turn per degree of the graph derivative')
    d=g.diff()
    a,b,r=d.gcdex(d.diff())
    require(r.as_expr()==1,'count unresolved. Derivative is not square-free')
    sample=next(i for i in range(m+1) if d.eval(i)!=0)
    curve,first=expression(g)
    slope,second=expression(d)
    curv=expression(d.diff())[0]
    path=vec(['t']+[expression(p)[0] for p in ps[1:-1]]+['curve t'])
    poly=' + '.join(f'Polynomial.C {rat(v)} * Polynomial.X^{k}' for (k,),v in d.terms())
    out=[f"""noncomputable def curve (t : ℝ) := {curve}
noncomputable def path (t : ℝ) : Vec {n+1} := {path}

theorem graphExact (x : Vec {n+1}) : original x = 0 ↔ x = path (x 0) := by
  constructor
  · intro h"""]
    put=out.append
    for j in range(1,n+1):
        subs=', '.join('e'+str(i) for i in range(1,j))
        if triangular:
            put(f"""    have e{j} : x {j} = path (x 0) {j} := by
      have row := congrFun h {j-1}
      simp [original] at row""")
            if subs:
                put(f'      try simp only [{subs}] at row')
            put('      simp [path,curve] at row ⊢\n      linarith only [row]')
            continue
        rownames=', '.join(f'row{l}' for l in range(n))
        put(f'    have e{j} : x {j} = path (x 0) {j} := by')
        for l in range(n):
            put(f'      have row{l} := congrFun h {l}')
            put(f'      simp [original] at row{l}')
            if subs:
                put(f'      try simp only [{subs}] at row{l}')
                put(f'      try simp [path,curve] at row{l}')
        put('      simp [path,curve]')
        put(f'      linarith only [{rownames}]')
    put('    funext i\n    fin_cases i\n    · rfl')
    for j in range(1,n+1):
        put(f'    · exact e{j}')
    put(f"""  · intro h
    conv => lhs; arg 1; rw [h]
    funext i
    fin_cases i <;> simp [original,path,curve] <;> ring

theorem slope (t : ℝ) : deriv curve t = {slope} := by
  unfold curve
  refine Eq.trans {first}.deriv ?_
  ring

theorem curvature (t : ℝ) : deriv (deriv curve) t = {curv} := by
  rw [show deriv curve = fun u => {slope.replace('t^','u^')} from funext slope]
  refine Eq.trans {second}.deriv ?_
  ring

theorem simple (t : ℝ) (h : deriv curve t = 0) : deriv (deriv curve) t ≠ 0 := by
  intro e
  have bez : ({expression(a)[0]}) * deriv curve t +
      ({expression(b)[0]}) * deriv (deriv curve) t = 1 := by
    rw [curvature,slope]
    ring
  rw [h,e] at bez
  norm_num at bez

theorem critical (t : ℝ) (k : Fin {n}) (v : Vec {n+1})
    (h : TurnAt (border model k) (par {n}) (path t) v) : deriv curve t = 0 := by
  have ds : DifferentiableAt ℝ path t := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [path,curve] <;> fun_prop
  have sol (s : ℝ) : (border model k (path s)).1 = 0 := by
    funext i
    apply (sameZeros _ i).mpr
    exact congrFun ((graphExact (path s)).mpr rfl) i
  exact GraphCount.critical_of_turn ds.hasDerivAt sol h

theorem exactCount :
    ∃ S : Finset ℝ, S.card = {m} ∧
      (∀ t, deriv curve t = 0 ↔ t ∈ S) ∧
      (∀ t ∈ S, path t ∈ region model pieces ∧ deriv (deriv curve) t ≠ 0 ∧
        ∃ k v, TurnAt (border model k) (par {n}) (path t) v) := by
  classical""")
    for j,item in enumerate(c['folds']):
        k=item['certificate']['pivot']
        put(f"""  obtain ⟨z{j},⟨hz{j},_,mem{j},_,turn{j},_⟩,_⟩ := isolated{j}
  let t{j} := base {n} z{j} 0
  have eq{j} : base {n} z{j} = path t{j} := (graphExact _).mp (branch.2.1 _ mem{j})
  rw [eq{j}] at mem{j} turn{j}
  have root{j} := critical t{j} {k} _ turn{j}""")
        for i in range(j):
            put(f"""  have ne{i}_{j} : t{i} ≠ t{j} := by
    intro e
    exact separate{i}_{j} _ _ hz{i} hz{j} (eq{i}.trans ((congrArg path e).trans eq{j}.symm))""")
    vals=', '.join(f't{i}' for i in range(m))
    put('  let S : Finset ℝ := '+('{'+vals+'}' if m else '∅'))
    put(f'  have card : S.card = {m} := by')
    for i in range(m-1):
        tail=', '.join(f't{j}' for j in range(i+1,m))
        neg=', '.join(f'ne{i}_{j}' for j in range(i+1,m))
        put(f'    have no{i} : t{i} ∉ ({{{tail}}} : Finset ℝ) := by simp [{neg}]')
    put('    unfold S')
    for i in range(m-1):
        put(f'    rw [Finset.card_insert_of_notMem no{i}]')
    put('    simp')
    put(f"""  have back : ∀ t ∈ S, deriv curve t = 0 ∧ path t ∈ region model pieces ∧
      deriv (deriv curve) t ≠ 0 ∧ ∃ k v, TurnAt (border model k) (par {n}) (path t) v := by
    intro t ht""")
    if m:
        put('    simp only [S,Finset.mem_insert,Finset.mem_singleton] at ht')
        put('    rcases ht with '+' | '.join(['rfl']*m))
        for j,item in enumerate(c['folds']):
            put(f"    · exact ⟨root{j},mem{j},simple _ root{j},{item['certificate']['pivot']},_,turn{j}⟩")
    else:
        put('    simp [S] at ht')
    put(f"""  refine ⟨S,card,?_,fun t ht => (back t ht).2⟩
  let q : Polynomial ℝ := {poly}
  apply GraphCount.exhaust q (deriv curve) S
  · intro t
    rw [slope]
    simp [q]
    <;> ring
  · exact ⟨{sample},by norm_num [slope]⟩
  · rw [card]
    unfold q
    compute_degree
    <;> norm_num
  · exact fun t ht => (back t ht).1
#print axioms graphExact
#print axioms exactCount""")
    return '\n'.join(out),m
