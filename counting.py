"""Exact scalar graph proposals. Lean re-proves the polynomial identities and region tests."""
from cap10 import parse, evaluate, require, D, digest, discover


def polynomial(model):
    import sympy as sp
    names, rows, _ = parse(model)
    if len(rows) != 1:
        return None
    x, p = sp.symbols('x p')
    f = evaluate(rows[0][0], {names[0]:x, names[1]:p, None:sp.Integer}, sp.exp)
    if not f.is_polynomial(x,p):
        return None
    b = f.diff(p)
    if not b.is_Rational or not b:
        return None
    return sp.Poly(-f.subs(p,0)/b, x, domain=sp.QQ)


def supplement(c, box, inside):
    """Extra seeds only. A failed seed has no bearing on a proof of absence."""
    import sympy as sp
    from graph_count import reduce_graph
    ps = reduce_graph(c['model'])
    if ps is None:
        return
    n = len(ps)-1
    g = ps[-1]
    if g.degree() < 2 or g.degree() > 32:
        return
    for (a,b), multiplicity in g.diff().intervals(eps=sp.Rational(1,10**45)):
        if multiplicity != 1:
            continue
        x = (a+b)/2
        if not any(abs(D*x-t['center'][0]) <= t['radius'] for t in c['charts']):
            continue
        try:
            w = discover(dict(c['model'], seed=[str(p.eval(x)) for p in ps]))
            w.update(model=c['model'],sha256=c['sha256'])
            X = box(w)[:n]+[box(w)[-1]]
            j = next(i for i,t in enumerate(c['charts']) if inside(t,X))
            if all(any(u.h<v.l or v.h<u.l for u,v in zip(X,box(r['certificate'])[:n]+[box(r['certificate'])[-1]]))
                   for r in c['folds']):
                c['folds'].append(dict(chart=j,certificate=w))
        except (ValueError, ArithmeticError, StopIteration):
            continue


def rat(t):
    return f'(({int(t.p)} : ℝ) / {int(t.q)})'


def expression(poly):
    terms, proofs = [], []
    for (n,), a in poly.terms():
        terms.append(f'{rat(a)} * t^{n}')
        proofs.append(f"(((hasDerivAt_id' t).pow {n}).const_mul {rat(a)})")
    proof = proofs[0]
    for q in proofs[1:]:
        proof = f'({proof}.add {q})'
    return ' + '.join(terms),proof


def count_source(c):
    g = polynomial(c['model'])
    if g is None or (g.degree() >= 1 and len(g.diff().ground_roots()) != g.diff().degree()):
        from graph_count import degree_proof
        return degree_proof(c)
    require(g is not None and 1 <= g.degree() <= 12,
            'count unresolved. Need a scalar polynomial graph of degree 1 to 12')
    d = g.diff()
    roots = sorted(d.ground_roots())
    require(len(roots)==d.degree(),
            'count unresolved. Derivative must split into distinct rational roots')
    curve, first = expression(g)
    slope, second = expression(d)
    curvature,_ = expression(d.diff())
    factors = rat(d.LC()) + ''.join(f' * (t - {rat(x)})' for x in roots)
    out = [f"""noncomputable def curve (t : ℝ) := {curve}
theorem graphExact (x p : ℝ) : original ![x,p] 0 = 0 ↔ p = curve x := by
  simp only [original,curve,Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor <;> intro h <;> linarith
theorem slope (t : ℝ) : deriv curve t = {slope} := by
  unfold curve
  refine Eq.trans {first}.deriv ?_
  ring
theorem curvature (t : ℝ) : deriv (deriv curve) t = {curvature} := by
  rw [show deriv curve = fun u => {slope.replace('t^','u^')} from funext slope]
  refine Eq.trans {second}.deriv ?_
  ring
theorem factor (t : ℝ) : deriv curve t = {factors} := by
  rw [slope]
  ring"""]
    present=[]
    for k,x in enumerate(roots):
        pt = f'![{rat(x)},curve {rat(x)}]'
        coords = [D*x,D*g.eval(x)]
        failures=[]
        for i,a in enumerate(c['charts']):
            phase = sum(w*y for w,y in zip(a['normal'],coords))
            bad = next((j for j,y in enumerate(coords) if abs(y-a['center'][j])>a['radius']),None)
            if bad is None and a['lo']<=phase<=a['hi']:
                present.append(k)
                out.append(f"""theorem member{k} : {pt} ∈ region model pieces := by
  refine ⟨p{i},by simp [pieces],?_,?_,?_⟩
  · intro j
    apply (sameZeros _ j).mpr
    fin_cases j
    exact (graphExact _ _).mpr rfl
  · unfold inBox
    rw [mem_closedBall, dist_pi_le_iff (by norm_num [p{i},dec,D])]
    intro j
    fin_cases j <;> norm_num [curve,p{i},Cert.center,dec,D,Real.dist_eq,abs_le]
  · norm_num [curve,p{i},span,real,Formula.eval,dec,D]""")
                break
            if bad is None:
                failures.append(f'  · have h := hx.2.2\n    norm_num [curve,p{i},span,real,Formula.eval,dec,D] at h')
            else:
                failures.append(f'''  · have h := hx.2.1
    unfold inBox at h
    rw [mem_closedBall, dist_pi_le_iff (by norm_num [p{i},dec,D])] at h
    have b := h {bad}
    norm_num [curve,p{i},Cert.center,dec,D,Real.dist_eq,abs_le] at b''')
        else:
            cases = ' | '.join(['rfl']*len(failures))
            out.append(f"""theorem outside{k} : {pt} ∉ region model pieces := by
  rintro ⟨a, ha, hx⟩
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with {cases}
""" + '\n'.join(failures))
    points = ', '.join(rat(roots[k]) for k in present)
    enum = '{'+points+'}' if present else '∅'
    options = ' ∨ '.join(f't = {rat(x)}' for x in roots) or 'False'
    cases = ' | '.join(['rfl']*len(roots))
    forward = ('    rcases h with '+cases+'\n'+ '\n'.join(
        '    · norm_num' if k in present else f'    · exact (outside{k} hm).elim'
        for k in range(len(roots)))) if roots else '    exact h.elim'
    back = ('    simp only [Finset.mem_insert,Finset.mem_singleton] at h\n    rcases h with '+
            ' | '.join(['rfl']*len(present))+'\n'+'\n'.join(
            f'    · exact ⟨member{k},by norm_num [factor],by norm_num [curvature]⟩' for k in present)) if present else '    simp at h'
    out.append(f"""theorem critical (t : ℝ) : deriv curve t = 0 ↔ {options} := by
  rw [factor]
  norm_num [mul_eq_zero,sub_eq_zero,or_assoc{",add_eq_zero_iff_eq_neg" if any(r < 0 for r in roots) else ""}]
theorem exactCount :
    ∃ S : Finset ℝ, S.card = {len(present)} ∧
      (∀ t, (![t,curve t] ∈ region model pieces ∧ deriv curve t = 0) ↔ t ∈ S) ∧
      (∀ t ∈ S, deriv (deriv curve) t ≠ 0) := by
  classical
  let S : Finset ℝ := {enum}
  have back : ∀ t ∈ S, ![t,curve t] ∈ region model pieces ∧ deriv curve t = 0 ∧
      deriv (deriv curve) t ≠ 0 := by
    intro t h
    unfold S at h
{back}
  refine ⟨S,by norm_num [S,Finset.card_insert_of_notMem],?_,fun t h => (back t h).2.2⟩
  intro t
  constructor
  · rintro ⟨hm,h⟩
    rw [critical] at h
    unfold S
{forward}
  · intro h
    exact ⟨(back t h).1,(back t h).2.1⟩
#print axioms graphExact
#print axioms exactCount""")
    return '\n'.join(out),len(present)
