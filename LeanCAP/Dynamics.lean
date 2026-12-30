import LeanCAP.NormalForms
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Local coordinates are centered at an arbitrary moving equilibrium. -/
noncomputable section
namespace LeanCAP.Dynamics
open Real

/-- Linear response of a moving branch from the differentiated residual. -/
theorem response {x f : ℝ → ℝ} {t a b v : ℝ} (hx : HasDerivAt x v t)
    (hf : HasDerivAt f (a*v+b) t) (zero : ∀ s, f s = 0) (ha : a ≠ 0) :
    deriv x t = -b/a := by
  have e := hf.unique (show HasDerivAt f 0 t by
    rw [show f = fun _ => (0:ℝ) from funext zero]
    exact hasDerivAt_const _ _)
  rw [hx.deriv, eq_div_iff ha]; linarith

/-- Multiplication by a state-dependent positive speed preserves simple-root signs. -/
theorem speed {g f : ℝ → ℝ} {x v : ℝ} (hz : f x = 0)
    (hf : HasDerivAt f v x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y => g y * f y) (g x * v) x := by
  simpa [hz] using hg.hasDerivAt.mul hf

theorem exchange (a b c : ℝ) (hb : 0 < b) (g : ℝ → ℝ)
    (hg : ∀ x, 0 < g x) (dg : Differentiable ℝ g) :
    let f := fun x => g x * ((x-c)*(a-b*(x-c)))
    (∀ x, f x = 0 ↔ x = c ∨ x = c+a/b) ∧
    HasDerivAt f (g c*a) c ∧
    HasDerivAt f (g (c+a/b)*(-a)) (c+a/b) := by
  dsimp only
  have D (x : ℝ) : HasDerivAt (fun y => (y-c)*(a-b*(y-c))) (a-2*b*(x-c)) x := by
    have h := (hasDerivAt_id' x).sub_const c
    convert h.mul ((h.const_mul b).const_sub a) using 1 <;> ring
  have z : a-b*((c+a/b)-c) = 0 := by field_simp; ring
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [mul_eq_zero, or_iff_right (hg x).ne', mul_eq_zero, sub_eq_zero]
    have h : a-b*(x-c)=0 ↔ x=c+a/b := by
      rw [← sub_eq_iff_eq_add', eq_div_iff hb.ne']; constructor <;> intro h <;> linarith
    rw [h]
  · simpa using speed (f:=fun y => (y-c)*(a-b*(y-c))) (by simp) (D c) (dg c)
  · have h := speed (f:=fun y => (y-c)*(a-b*(y-c))) (by dsimp only; rw [z,mul_zero])
      (D (c+a/b)) (dg (c+a/b))
    rwa [show a-2*b*(c+a/b-c) = -a by linarith] at h

theorem fork (a b c : ℝ) (hb : 0 < b) (g : ℝ → ℝ)
    (hg : ∀ x, 0 < g x) (dg : Differentiable ℝ g) :
    let f := fun x => g x * ((x-c)*(a-b*(x-c)^2))
    (∀ x, f x = 0 ↔ x=c ∨ (0<a ∧ (x=c+√(a/b) ∨ x=c-√(a/b)))) ∧
    HasDerivAt f (g c*a) c ∧
    (∀ x, x ≠ c → f x = 0 → HasDerivAt f (g x*(-2*a)) x) := by
  dsimp only
  have D (x : ℝ) : HasDerivAt (fun y => (y-c)*(a-b*(y-c)^2)) (a-3*b*(x-c)^2) x := by
    have h := (hasDerivAt_id' x).sub_const c
    convert h.mul (((h.pow 2).const_mul b).const_sub a) using 1 <;> simp <;> ring
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [mul_eq_zero,or_iff_right (hg x).ne']
    rw [show (x-c)*(a-b*(x-c)^2) = 1*a*(x-c)-b*(x-c)^3 by ring]
    have E := ((LeanCAP.NormalForms.pitchfork 1 b (by norm_num) hb).2.2 a).1 (x-c)
    dsimp only at E
    rw [E,one_mul,sub_eq_zero]
    constructor
    · rintro (h|⟨h,d|d⟩)
      · exact .inl h
      · exact .inr ⟨h,.inl (by linarith)⟩
      · exact .inr ⟨h,.inr (by linarith)⟩
    · rintro (h|⟨h,d|d⟩)
      · exact .inl h
      · exact .inr ⟨h,.inl (by linarith)⟩
      · exact .inr ⟨h,.inr (by linarith)⟩
  · simpa using speed (f:=fun y => (y-c)*(a-b*(y-c)^2)) (by simp) (D c) (dg c)
  · intro x hx hz
    have zero := (mul_eq_zero.mp hz).resolve_left (hg x).ne'
    have e := (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hx)
    have d := speed (f:=fun y => (y-c)*(a-b*(y-c)^2)) zero (D x) (dg x)
    rwa [show a-3*b*(x-c)^2 = -2*a by linarith] at d

def fx (a b : ℝ) (g w : ℝ → ℝ) (x y : ℝ) :=
  let s := x^2+y^2
  g s*(a-b*s)*x-w s*y
def fy (a b : ℝ) (g w : ℝ → ℝ) (x y : ℝ) :=
  let s := x^2+y^2
  w s*x+g s*(a-b*s)*y

theorem radial (a b : ℝ) (g w : ℝ → ℝ) (x y : ℝ) :
    x*fx a b g w x y + y*fy a b g w x y =
    (x^2+y^2)*g (x^2+y^2)*(a-b*(x^2+y^2)) := by unfold fx fy; dsimp; ring

/-- Linearization on every direction and complex crossing pair. -/
theorem crossing (a b : ℝ) (g w : ℝ → ℝ) (dg : Differentiable ℝ g)
    (dw : Differentiable ℝ w) (x y : ℝ) :
    HasDerivAt (fun t => fx a b g w (t*x) (t*y)) (g 0*a*x-w 0*y) 0 ∧
    HasDerivAt (fun t => fy a b g w (t*x) (t*y)) (w 0*x+g 0*a*y) 0 ∧
    (∀ z : ℂ, Spectral.det2 (g 0*a) (-w 0) (w 0) (g 0*a) z = 0 ↔
      z = ↑(g 0*a) + ↑(w 0)*Complex.I ∨ z = ↑(g 0*a) - ↑(w 0)*Complex.I) := by
  have u := (hasDerivAt_id' (0:ℝ)).mul_const x
  have v := (hasDerivAt_id' (0:ℝ)).mul_const y
  have h := (u.pow 2).add (v.pow 2)
  have G := ((dg _).hasDerivAt.comp 0 h).mul ((h.const_mul b).const_sub a)
  have W := (dw _).hasDerivAt.comp 0 h
  refine ⟨?_,?_,?_⟩
  · convert (G.mul u).sub (W.mul v) using 1 <;> simp [fx,Function.comp_def,Pi.pow_apply]
  · convert (W.mul u).add (G.mul v) using 1 <;> simp [fy,Function.comp_def,Pi.pow_apply]
  · intro z
    rw [show Spectral.det2 (g 0*a) (-w 0) (w 0) (g 0*a) z =
      (z-(↑(g 0*a)+↑(w 0)*Complex.I))*(z-(↑(g 0*a)-↑(w 0)*Complex.I)) by
        unfold Spectral.det2
        push_cast
        linear_combination (w 0:ℂ)^2 * Complex.I_sq]
    simp [mul_eq_zero,sub_eq_zero]

/-- Exact periodic solution, with a possibly amplitude-dependent angular speed. -/
theorem cycle (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g w : ℝ → ℝ) (hw : 0 < w (a/b)) :
    ∃ T : ℝ, 0 < T ∧ T*w (a/b) = 2*π ∧
    ∃ X Y : ℝ → ℝ, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
    ∀ t, X t^2+Y t^2 = a/b ∧ HasDerivAt X (fx a b g w (X t) (Y t)) t ∧
      HasDerivAt Y (fy a b g w (X t) (Y t)) t := by
  let r := √(a/b)
  let u := w (a/b)
  have hu : 0 < u := hw
  have hr : 0 < r := by unfold r; positivity
  have sq : r^2=a/b := Real.sq_sqrt (by positivity)
  refine ⟨2*π/u,by positivity,div_mul_cancel₀ _ hu.ne',fun t => r*cos (t*u),
    fun t => r*sin (t*u),?_,?_,?_,?_⟩
  · dsimp only
    rw [zero_mul,cos_zero,show 2*π/u/2*u = π by field_simp]
    rw [cos_pi]; linarith
  · intro t; dsimp only; rw [add_mul,div_mul_cancel₀ _ hu.ne',cos_add_two_pi]
  · intro t; dsimp only; rw [add_mul,div_mul_cancel₀ _ hu.ne',sin_add_two_pi]
  · intro t
    have e : (r*cos (t*u))^2+(r*sin (t*u))^2=a/b := by
      rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,sq]
    have D := (hasDerivAt_id' t).mul_const u
    refine ⟨e,?_,?_⟩
    · unfold fx; dsimp only; rw [e,mul_div_cancel₀ _ hb.ne']
      convert ((Real.hasDerivAt_cos (t*u)).comp t D).const_mul r using 1 <;> simp [Function.comp_def,u] <;> ring
    · unfold fy; dsimp only; rw [e,mul_div_cancel₀ _ hb.ne']
      convert ((Real.hasDerivAt_sin (t*u)).comp t D).const_mul r using 1 <;> simp [Function.comp_def,u] <;> ring

/-- A nonlinear Lyapunov estimate along any solution on a time interval.
For a ≤ 0 take k = 0. For a > 0 take k = a/b. -/
theorem trap (a b k : ℝ) (hb : 0 < b) (g w X Y : ℝ → ℝ)
    (hg : ∀ s, 0 ≤ s → 0 < g s) (hk : (a ≤ 0 ∧ k=0) ∨ a=b*k)
    (D : Set ℝ) (hD : Convex ℝ D)
    (dx : ∀ t ∈ D, HasDerivAt X (fx a b g w (X t) (Y t)) t)
    (dy : ∀ t ∈ D, HasDerivAt Y (fy a b g w (X t) (Y t)) t) :
    AntitoneOn (fun t => (X t^2+Y t^2-k)^2) D := by
  let s := fun t => X t^2+Y t^2
  have dv (t : ℝ) (ht : t ∈ D) :
      HasDerivAt (fun t => (X t^2+Y t^2-k)^2)
        (4*(s t-k)*s t*g (s t)*(a-b*s t)) t := by
    convert ((((dx t ht).pow 2).add ((dy t ht).pow 2)).sub_const k).pow 2 using 1 <;>
      simp [s,fx,fy] <;> ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD
    (f' := fun t => 4*(s t-k)*s t*g (s t)*(a-b*s t))
  · intro t ht; exact (dv t ht).continuousAt.continuousWithinAt
  · intro t ht; exact (dv t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hs : 0 ≤ s t := by unfold s; positivity
    have h := hg (s t) hs
    rcases hk with ⟨ha,rfl⟩|ha
    · apply mul_nonpos_of_nonneg_of_nonpos
      · rw [sub_zero]; positivity
      · exact sub_nonpos.mpr (ha.trans (by positivity))
    · rw [ha,show 4*(s t-k)*s t*g (s t)*(b*k-b*s t) =
        -(4*b*s t*g (s t)*(s t-k)^2) by ring]
      exact neg_nonpos.mpr (by positivity)


/-- Local scalar root test for a reduced equation. It also applies to a
return-map displacement, provided the return map has been justified. -/
theorem isolated {F : ℝ → ℝ} {l u : ℝ} (lu : l < u)
    (ct : ContinuousOn F (Set.Icc l u)) (anti : StrictAntiOn F (Set.Icc l u))
    (hl : 0 < F l) (hu : F u < 0) :
    ∃! x : ℝ, x ∈ Set.Ioo l u ∧ F x = 0 := by
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' lu.le ct (show (0:ℝ) ∈ Set.Icc (F u) (F l) from ⟨hu.le,hl.le⟩)
  have hx' : x ∈ Set.Ioo l u := by
    exact ⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩
  exact ⟨x,⟨hx',h⟩,fun y hy => anti.injOn (Set.Ioo_subset_Icc_self hy.1) hx (hy.2.trans h.symm)⟩

/-- Scalar transcritical reduction with arbitrary strictly decreasing quotient. -/
theorem reducedExchange {H : ℝ → ℝ} {c l u : ℝ} (hc : c ∈ Set.Ioo l u)
    (ct : ContinuousOn H (Set.Icc l u)) (anti : StrictAntiOn H (Set.Icc l u))
    (hl : 0 < H l) (hu : H u < 0) :
    ∃ z ∈ Set.Ioo l u, (∀ x ∈ Set.Icc l u, (x-c)*H x = 0 ↔ x=c ∨ x=z) ∧
      (z = c ↔ H c = 0) ∧ (c < z ↔ 0 < H c) := by
  obtain ⟨z,⟨hz,e⟩,_⟩ := isolated (hc.1.trans hc.2) ct anti hl hu
  have hzc := Set.Ioo_subset_Icc_self hz
  have hcc := Set.Ioo_subset_Icc_self hc
  refine ⟨z,hz,?_,?_,?_⟩
  · intro x hx
    rw [mul_eq_zero,sub_eq_zero]
    exact or_congr Iff.rfl ⟨fun h => anti.injOn hx hzc (h.trans e.symm),by rintro rfl; exact e⟩
  · exact ⟨by rintro rfl; exact e,fun h => anti.injOn hzc hcc (e.trans h.symm)⟩
  · constructor
    · intro h; have t := anti hcc hzc h; linarith
    · intro h
      by_contra! le
      have a := anti.antitoneOn hzc hcc le
      linarith

/-- The radial equation changes sign across the cycle. -/
theorem crossingRadius {H : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (ct : ContinuousOn H (Set.Icc 0 u)) (anti : StrictAntiOn H (Set.Icc 0 u))
    (endNeg : H u < 0) :
    (0 < H 0 ↔ ∃! r : ℝ, r ∈ Set.Ioo 0 u ∧ H r = 0) := by
  refine ⟨fun hp => isolated hu ct anti hp endNeg,?_⟩
  rintro ⟨r,⟨hr,e⟩,_⟩
  have a := anti (show (0:ℝ) ∈ Set.Icc 0 u from ⟨le_rfl,hu.le⟩)
    (Set.Ioo_subset_Icc_self hr) hr.1
  linarith

/-- Squared amplitude reduction for an arbitrary decreasing nonlinear feedback. -/
theorem reducedFork {H : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (ct : ContinuousOn H (Set.Icc 0 u)) (anti : StrictAntiOn H (Set.Icc 0 u))
    (endNeg : H u < 0) (h : 0 < H 0) :
    ∃ r : ℝ, 0 < r ∧ r^2 < u ∧
      ∀ x : ℝ, x^2 ≤ u → (x*H (x^2) = 0 ↔ x=0 ∨ x=r ∨ x= -r) := by
  obtain ⟨s,⟨hs,e⟩,_⟩ := (crossingRadius hu ct anti endNeg).mp h
  have he := Real.sq_sqrt hs.1.le
  refine ⟨√s,Real.sqrt_pos.2 hs.1,by rw [he]; exact hs.2,?_⟩
  intro x hx
  rw [mul_eq_zero]
  refine or_congr Iff.rfl ?_
  constructor
  · intro z
    have eq := anti.injOn (show x^2 ∈ Set.Icc 0 u from ⟨sq_nonneg _,hx⟩)
      (Set.Ioo_subset_Icc_self hs) (z.trans e.symm)
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (eq.trans he.symm)
  · rintro (rfl|rfl) <;> simp [he,e]


/-- A circle need only be invariant after mapping into state space.
The vector field away from this image is unrestricted. -/
theorem mappedOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (P : ℝ × ℝ → E) (D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))
    (a w : ℝ) (ha : 0 < a) (hw : 0 < w)
    (sep : P (√a,0) ≠ P (-√a,0))
    (tangent : ∀ u v : ℝ, u^2+v^2=a →
      HasFDerivAt P (D (u,v)) (u,v) ∧
      D (u,v) (-w*v,w*u) = F (P (u,v))) :
    ∃ T : ℝ, 0<T ∧ T*w=2*π ∧ ∃ X : ℝ → E,
      X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧
      ∀ t, HasDerivAt X (F (X t)) t := by
  let T := 2*π/w
  let U := fun t => √a*cos (t*w)
  let V := fun t => √a*sin (t*w)
  have ht : T*w=2*π := div_mul_cancel₀ _ hw.ne'
  refine ⟨T,by unfold T; positivity,ht,fun t => P (U t,V t),?_,?_,?_⟩
  · have half : T/2*w=π := by linarith
    simpa [U,V,half] using sep
  · intro t
    dsimp only [U,V]
    rw [add_mul,ht,cos_add_two_pi,sin_add_two_pi]
  · intro t
    have e : U t^2+V t^2=a := by
      unfold U V
      rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sq_sqrt ha.le]
    have d := (hasDerivAt_id' t).mul_const w
    have du : HasDerivAt U (-w*V t) t := by
      convert ((Real.hasDerivAt_cos (t*w)).comp t d).const_mul (√a) using 1 <;>
        simp [U,V,Function.comp_def] <;> ring
    have dv : HasDerivAt V (w*U t) t := by
      convert ((Real.hasDerivAt_sin (t*w)).comp t d).const_mul (√a) using 1 <;>
        simp [U,V,Function.comp_def] <;> ring
    obtain ⟨hp,hf⟩ := tangent _ _ e
    change HasDerivAt (P ∘ (fun t => (U t,V t))) (F (P (U t,V t))) t
    rw [← hf]
    exact hp.comp_hasDerivAt t (du.prodMk dv)

/-- At fixed bootstrap draws, a change of transition input propagates through
a nonzero scalar coefficient. The additive term is held fixed. -/
theorem gateEffect (a b gamma center u v : ℝ)
    (hb : b ≠ 0) (hg : gamma ≠ 0) (hne : u ≠ v) :
    a + b * (1 + Real.exp (-gamma*(u-center)))⁻¹ ≠
    a + b * (1 + Real.exp (-gamma*(v-center)))⁻¹ := by
  intro h
  have hh := mul_left_cancel₀ hb (add_left_cancel h)
  have eq := Real.exp_injective (add_left_cancel (inv_injective hh))
  exact hne (sub_left_inj.mp (mul_left_cancel₀ (neg_ne_zero.mpr hg) eq))

theorem publishedInputs :
    (3508982/1000000 : ℝ) - 1794161/1000000 = 1714821/1000000 ∧
    (3508982/1000000 : ℝ) ≠ 1794161/1000000 := by norm_num


/-- Return maps can describe sections of flows in any state space.
The trajectory and closing hypotheses are separate obligations. -/
theorem returnHopf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (P D : ℝ → ℝ → ℝ) (μ a b : ℝ)
    (hm : 0 < μ) (ha : 0 < a) (hb : 0 < b)
    (ct : Continuous (D μ))
    (factor : ∀ r, P μ r - r = r * D μ r)
    (err : ∀ r, 0 ≤ r → r^2 ≤ 2*a*μ/b →
      |D μ r - (a*μ-b*r^2)| ≤ a*μ/4)
    (close : ∀ r, 0 < r → r^2 ≤ 2*a*μ/b → P μ r = r →
      ∃ T : ℝ, 0 < T ∧ ∃ X : ℝ → E, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧
        ∀ t, HasDerivAt X (F μ (X t)) t) :
    ∃ r : ℝ, 0 < r ∧ a*μ/(2*b) ≤ r^2 ∧ r^2 ≤ 2*a*μ/b ∧ P μ r = r ∧
      ∃ T : ℝ, 0 < T ∧ ∃ X : ℝ → E, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧
        ∀ t, HasDerivAt X (F μ (X t)) t := by
  let l := √(a*μ/(2*b))
  let u := √(2*a*μ/b)
  have hl : 0 < l := by unfold l; positivity
  have hu : 0 < u := by unfold u; positivity
  have el : l^2=a*μ/(2*b) := Real.sq_sqrt (by positivity)
  have eu : u^2=2*a*μ/b := Real.sq_sqrt (by positivity)
  have pl : b*l^2=a*μ/2 := by rw [el]; field_simp
  have pu : b*u^2=2*a*μ := by rw [eu]; field_simp
  have sq : l^2 ≤ u^2 := le_of_mul_le_mul_left (by rw [pl,pu]; nlinarith [mul_pos ha hm]) hb
  have lu : l ≤ u := by nlinarith
  have dl := (abs_le.mp (err l hl.le (sq.trans_eq eu))).1
  have du := (abs_le.mp (err u hu.le eu.le)).2
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' lu ct.continuousOn
    (show (0:ℝ) ∈ Set.Icc (D μ u) (D μ l) from
      ⟨by linarith [mul_pos ha hm],by linarith [mul_pos ha hm]⟩)
  have pos := hl.trans_le hr.1
  have top : r^2 ≤ 2*a*μ/b := by rw [← eu]; nlinarith [hr.2]
  have fix : P μ r = r := sub_eq_zero.mp (by rw [factor,e,mul_zero])
  exact ⟨r,pos,by rw [← el]; nlinarith [hr.1],top,fix,close r pos top fix⟩

/-- Linearized transverse evolution in a scalar autonomous equation. -/
theorem multiplier (f : ℝ → ℝ) (s d T : ℝ) (hs : f s=0)
    (hd : HasDerivAt f d s) (h : 0 < s) (hm : 0 < d) (ht : 0 < T) :
    HasDerivAt (fun x => -2*x*f x) (-2*s*d) s ∧
    ∃ V : ℝ → ℝ, V 0=1 ∧ (∀ t, HasDerivAt V (-2*s*d*V t) t) ∧
      V T = exp (-2*s*d*T) ∧ 0 < V T ∧ V T < 1 := by
  refine ⟨?_,fun t => exp (-2*s*d*t),by simp,?_,rfl,Real.exp_pos _,?_⟩
  · convert (((hasDerivAt_id' s).const_mul (-2:ℝ)).mul hd) using 1 <;> simp [hs]
  · intro t
    convert ((hasDerivAt_id' t).const_mul (-2*s*d)).exp using 1 <;> simp [mul_comm]
  · apply Real.exp_lt_one_iff.mpr
    have hp : 0 < 2*s*d*T := by positivity
    linarith

/-- Perturbations in squared radius shrink as long as both points stay in the certified interval. -/
theorem radialStability (f : ℝ → ℝ) (l h s : ℝ) (hs : f s=0)
    (inside : s ∈ Set.Icc l h) (mono : StrictMonoOn f (Set.Icc l h))
    (S : ℝ → ℝ) (I : Set ℝ) (conv : Convex ℝ I)
    (valid : ∀ t ∈ I, S t ∈ Set.Icc l h)
    (pos : ∀ t ∈ I, 0 ≤ S t)
    (ode : ∀ t ∈ I, HasDerivAt S (-2*S t*f (S t)) t) :
    AntitoneOn (fun t => (S t-s)^2) I := by
  have d (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun u => (S u-s)^2) (-4*S t*((S t-s)*f (S t))) t := by
    convert ((ode t ht).sub_const s).pow 2 using 1 <;> simp <;> ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos conv (f' := fun t => -4*S t*((S t-s)*f (S t)))
  · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (d t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    have hi := interior_subset ht
    apply mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (pos t hi))
    rcases le_total s (S t) with w|w
    · exact mul_nonneg (sub_nonneg.mpr w) (hs ▸ mono.monotoneOn inside (valid t hi) w)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr w) (hs ▸ mono.monotoneOn (valid t hi) inside w)

/-- Algebraic diagnostic for the bootstrap implementation. The first block
is outside the average and also appears in each simulated full predictor. -/
theorem bootstrapDifference (base : ℝ) {n : ℕ}
    (linear interaction : Fin n → ℝ) :
    (base + (∑ i, (linear i + interaction i)) / (n:ℝ)) -
    (base + (∑ i, interaction i) / (n:ℝ)) =
    (∑ i, linear i) / (n:ℝ) := by
  rw [Finset.sum_add_distrib]; ring

theorem bootstrapLinearLimit {n : ℕ} (hn : 0<n) (a : ℝ) :
    a + (∑ _i : Fin n, a + (0:ℝ)) / (n:ℝ) = 2*a := by
  have h : (n:ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul]
  field_simp
  <;> ring

/-- A scalar Poincare contraction with an interval-invariant return map.
This gives an error bound after every number of section crossings. -/
theorem iterateBound (P : ℝ → ℝ) (I : Set ℝ) (q z : ℝ)
    (hq : 0 ≤ q) (hz : z ∈ I) (fix : P z = z)
    (inv : ∀ x ∈ I, P x ∈ I)
    (bound : ∀ x ∈ I, ∀ y ∈ I, |P x-P y| ≤ q*|x-y|)
    (x : ℝ) (hx : x ∈ I) (n : ℕ) :
    P^[n] x ∈ I ∧ |P^[n] x-z| ≤ q^n*|x-z| := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := bound _ ih.1 z hz
    rw [fix] at h
    refine ⟨inv _ ih.1,h.trans ?_⟩
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2 hq

/-- Arbitrarily small periodic solutions on nonlinear invariant surfaces.
Only tangency on the selected circles is needed, in any ambient dimension. -/
theorem surfaceHopf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (P : ℝ → ℝ × ℝ → E)
    (D : ℝ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] E))
    (g w : ℝ → ℝ) (hg : Continuous g) (mono : StrictMono g) (g0 : g 0 = 0)
    (freq : ∀ s, 0 < s → 0 < w s)
    (sep : ∀ s, 0 < s → P (g s) (√s,0) ≠ P (g s) (-√s,0))
    (tangent : ∀ s, 0 < s → ∀ u v : ℝ, u^2+v^2=s →
      HasFDerivAt (P (g s)) (D (g s) (u,v)) (u,v) ∧
      D (g s) (u,v) (-(w s)*v,w s*u) = F (g s) (P (g s) (u,v))) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ Set.Ioo 0 δ,
      ∃ s ∈ Set.Ioo 0 ε, g s=μ ∧ ∃ T : ℝ, 0<T ∧ T*w s=2*π ∧
        ∃ X : ℝ → E, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧
          ∀ t, HasDerivAt X (F μ (X t)) t := by
  intro ε he
  refine ⟨g ε,by simpa [g0] using mono he,?_⟩
  intro μ hμ
  obtain ⟨s,_,e⟩ := intermediate_value_Icc he.le hg.continuousOn
    (show μ ∈ Set.Icc (g 0) (g ε) from ⟨by rw [g0]; exact hμ.1.le,hμ.2.le⟩)
  have pos : 0 < s := mono.lt_iff_lt.mp (by rw [e,g0]; exact hμ.1)
  have top : s < ε := mono.lt_iff_lt.mp (by rw [e]; exact hμ.2)
  refine ⟨s,⟨pos,top⟩,e,?_⟩
  rw [← e]
  exact mappedOrbit (F (g s)) (P (g s)) (D (g s)) s (w s) pos (freq s pos) (sep s pos) (tangent s pos)

/-- A validated shooting bracket can include integration and derivative errors.
The return and derivative enclosure must be supplied by the caller. -/
theorem encloseReturn (P J : ℝ → ℝ) (l h L H e q : ℝ)
    (lh : l < h) (left : l < L-e) (right : H+e < h)
    (pl : |P l-L| ≤ e) (ph : |P h-H| ≤ e) (contract : q < 1)
    (diff : ∀ x ∈ Set.Icc l h, HasDerivAt P (J x) x)
    (encl : ∀ x ∈ Set.Icc l h, |J x| ≤ q) :
    ∃ z ∈ Set.Ioo l h, P z=z ∧ |J z| < 1 ∧
      ∀ y ∈ Set.Icc l h, P y=y → y=z := by
  let f := fun x => x-P x
  have d (x : ℝ) (hx : x ∈ Set.Icc l h) : HasDerivAt f (1-J x) x :=
    (hasDerivAt_id' x).sub (diff x hx)
  have ct : ContinuousOn f (Set.Icc l h) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  have mono : StrictMonoOn f (Set.Icc l h) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 1-J x) (convex_Icc _ _) ct
    · exact fun x hx => (d x (interior_subset hx)).hasDerivWithinAt
    · intro x hx; exact sub_pos.mpr ((le_abs_self _).trans_lt ((encl x (interior_subset hx)).trans_lt contract))
  have lower : f l < 0 := by unfold f; linarith [(abs_le.mp pl).1]
  have upper : 0 < f h := by unfold f; linarith [(abs_le.mp ph).2]
  obtain ⟨z,hz,zero⟩ := intermediate_value_Icc lh.le ct
    (show (0:ℝ) ∈ Set.Icc (f l) (f h) from ⟨lower.le,upper.le⟩)
  have inner : z ∈ Set.Ioo l h :=
    ⟨lt_of_le_of_ne hz.1 (by rintro rfl; linarith),lt_of_le_of_ne hz.2 (by rintro rfl; linarith)⟩
  exact ⟨z,inner,(sub_eq_zero.mp zero).symm,(encl z hz).trans_lt contract,
    fun y hy e => mono.injOn hy hz ((show f y=0 from sub_eq_zero.mpr e.symm).trans zero.symm)⟩

/-- A row-sum envelope certifies every eigenpair of a transverse monodromy
matrix, without diagonalizability or real-spectrum assumptions. -/
theorem transverseSpectrum {n : ℕ} (A : Fin n → Fin n → ℂ) (q : ℝ)
    (hq : q < 1) (rows : ∀ i, ∑ j, ‖A i j‖ ≤ q)
    (z : ℂ) (v : Fin n → ℂ) (nz : ∃ i, v i ≠ 0)
    (eigen : ∀ i, ∑ j, A i j * v j = z*v i) : ‖z‖ < 1 := by
  obtain ⟨j,hj⟩ := nz
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) ⟨j,Finset.mem_univ _⟩
  have pos : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
  have b : ‖z‖*‖v i‖ ≤ q*‖v i‖ := by
    rw [← norm_mul,← eigen i]
    calc
      _ ≤ ∑ k, ‖A i k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ k, ‖A i k‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hi k hk) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (rows i) pos.le
  exact (le_of_mul_le_mul_right b pos).trans_lt hq

end LeanCAP.Dynamics
