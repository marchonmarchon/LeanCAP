"""Shifted bifurcation families with moving equilibria and nonlinear gains."""
from audit170 import require
from nonlinear190 import lit,q


def family(d):
    keys={'schema','kind','critical','rate','saturation','center','gain'}
    kind=d.get('kind')
    require(kind in ('transcritical','pitchfork','hopf'),'unknown family')
    dim=2 if kind=='hopf' else 1
    if dim==2: keys.update(['frequency','twist'])
    require(set(d)==keys and type(d['center']) is list and len(d['center'])==dim,'wrong family fields')
    p0,a,b,g=map(q,[d['critical'],d['rate'],d['saturation'],d['gain']])
    require(a>0 and b>0 and g>=0,'positive rate and saturation and nonnegative gain required')
    s=['import LeanCAP.Dynamics','open LeanCAP.Dynamics','namespace GlobalCheck',
       'noncomputable section','set_option maxHeartbeats 2000000',
       f'def mu (p : ℝ) := {lit(a)}*(p-{lit(p0)})',f'def b : ℝ := {lit(b)}',
       'theorem hb : 0 < b := by norm_num [b]',
       f'theorem onset (p : ℝ) : 0 < mu p ↔ {lit(p0)} < p := by',
       '  unfold mu; constructor <;> intro h <;> linarith',
       f'theorem transverse : HasDerivAt mu {lit(a)} {lit(p0)} := by',
       f"  unfold mu; simpa using (((hasDerivAt_id' {lit(p0)}).sub_const {lit(p0)}).const_mul {lit(a)})"]
    center=[]
    for i,row in enumerate(d['center']):
        require(type(row) is list and len(row)==3,'center needs constant, linear and quadratic terms')
        u,v,w=map(q,row)
        center.append([str(u+v*p0+w*p0*p0),str(v+2*w*p0)])
        s.extend([f'def c{i} (p : ℝ) := {lit(u)}+{lit(v)}*p+{lit(w)}*p^2',
                  f'theorem sensitivity{i} (p : ℝ) : HasDerivAt c{i} ({lit(v)}+2*{lit(w)}*p) p := by',
                  "  have h := hasDerivAt_id' p",
                  f'  convert ((h.const_mul {lit(v)}).const_add {lit(u)}).add ((h.pow 2).const_mul {lit(w)}) using 1 <;> simp [c{i}] <;> ring',
                  f'theorem atCritical{i} : c{i} {lit(p0)} = {lit(u+v*p0+w*p0*p0)} ∧',
                  f'    deriv c{i} {lit(p0)} = {lit(v+2*w*p0)} := by',
                  f'  rw [(sensitivity{i} _).deriv]; norm_num [c{i}]'])
    if dim==1:
        s.extend([f'def speedAt (p x : ℝ) := 1+{lit(g)}*(x-c0 p)^2',
                  'theorem gain (p x : ℝ) : 0 < speedAt p x := by unfold speedAt; positivity',
                  'theorem smooth (p : ℝ) : Differentiable ℝ (speedAt p) := by unfold speedAt; fun_prop'])
        if kind=='transcritical':
            s.extend(['def field (p x : ℝ) := speedAt p x*((x-c0 p)*(mu p-b*(x-c0 p)))',
                      'theorem result (p : ℝ) :',
                      '    (∀ x, field p x = 0 ↔ x=c0 p ∨ x=c0 p+mu p/b) ∧',
                      '    HasDerivAt (field p) (speedAt p (c0 p)*mu p) (c0 p) ∧',
                      '    HasDerivAt (field p) (speedAt p (c0 p+mu p/b)*(-mu p)) (c0 p+mu p/b) :=',
                      '  exchange (mu p) b (c0 p) hb (speedAt p) (gain p) (smooth p)'])
        else:
            s.extend(['def field (p x : ℝ) := speedAt p x*((x-c0 p)*(mu p-b*(x-c0 p)^2))',
                      'theorem result (p : ℝ) :',
                      '    (∀ x, field p x = 0 ↔ x=c0 p ∨ (0<mu p ∧',
                      '      (x=c0 p+Real.sqrt (mu p/b) ∨ x=c0 p-Real.sqrt (mu p/b)))) ∧',
                      '    HasDerivAt (field p) (speedAt p (c0 p)*mu p) (c0 p) ∧',
                      '    (∀ x, x ≠ c0 p → field p x = 0 → HasDerivAt (field p) (speedAt p x*(-2*mu p)) x) :=',
                      '  fork (mu p) b (c0 p) hb (speedAt p) (gain p) (smooth p)'])
    else:
        w,t=map(q,[d['frequency'],d['twist']])
        require(w>0 and t>=0,'positive frequency, nonnegative twist required')
        s.extend([f'def G (u : ℝ) := 1+{lit(g)}*u^2',f'def W (u : ℝ) := {lit(w)}+{lit(t)}*u^2',
                  'theorem dg : Differentiable ℝ G := by unfold G; fun_prop',
                  'theorem dw : Differentiable ℝ W := by unfold W; fun_prop',
                  'def F (p x y : ℝ) := fx (mu p) b G W (x-c0 p) (y-c1 p)',
                  'def H (p x y : ℝ) := fy (mu p) b G W (x-c0 p) (y-c1 p)',
                  'theorem equilibrium (p : ℝ) : F p (c0 p) (c1 p)=0 ∧ H p (c0 p) (c1 p)=0 := by simp [F,H,fx,fy]',
                  'theorem eigen (p : ℝ) (z : ℂ) : LeanCAP.Spectral.det2 (mu p) (-W 0) (W 0) (mu p) z=0 ↔',
                  '    z=↑(mu p)+↑(W 0)*Complex.I ∨ z=↑(mu p)-↑(W 0)*Complex.I := by',
                  '  simpa [G] using (crossing (mu p) b G W dg dw 0 0).2.2 z',
                  'theorem stable (p k : ℝ) (X Y : ℝ → ℝ) (D : Set ℝ) (hd : Convex ℝ D)',
                  '    (hk : (mu p ≤ 0 ∧ k=0) ∨ mu p=b*k)',
                  '    (dx : ∀ t ∈ D, HasDerivAt X (F p (X t) (Y t)) t)',
                  '    (dy : ∀ t ∈ D, HasDerivAt Y (H p (X t) (Y t)) t) :',
                  '    AntitoneOn (fun t => ((X t-c0 p)^2+(Y t-c1 p)^2-k)^2) D := by',
                  '  exact trap (mu p) b k hb G W (fun t => X t-c0 p) (fun t => Y t-c1 p)',
                  '    (by intros; unfold G; positivity) hk D hd (fun t ht => (dx t ht).sub_const _) (fun t ht => (dy t ht).sub_const _)',
                  f'theorem result (p : ℝ) (h : {lit(p0)} < p) :',
                  '    ∃ T : ℝ, 0 < T ∧ T*W (mu p/b)=2*Real.pi ∧',
                  '      ∃ X Y : ℝ → ℝ, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧',
                  '      ∀ t, (X t-c0 p)^2+(Y t-c1 p)^2=mu p/b ∧ HasDerivAt X (F p (X t) (Y t)) t ∧',
                  '        HasDerivAt Y (H p (X t) (Y t)) t := by',
                  '  obtain ⟨T,ht,et,X,Y,hx,px,py,e⟩ := cycle (mu p) b ((onset p).mpr h) hb G W (by unfold W; positivity)',
                  '  refine ⟨T,ht,et,fun t => X t+c0 p,fun t => Y t+c1 p,?_,?_,?_,?_⟩',
                  '  · simpa using hx','  · intro t; dsimp only; rw [px t]','  · intro t; dsimp only; rw [py t]',
                  '  · intro t; obtain ⟨r,u,v⟩ := e t',
                  '    refine ⟨by simpa using r,?_,?_⟩',
                  '    · simpa [F] using u.add_const (c0 p)',
                  '    · simpa [H] using v.add_const (c1 p)'])
    s.extend(['#print axioms result','end','end GlobalCheck',''])
    return '\n'.join(s),dict(kind=kind,critical=str(p0),crossing_rate=str(a),
                              center_and_derivative=center)
