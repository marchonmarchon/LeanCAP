import Mathlib.Tactic.LinearCombination
import LeanCAP.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace LeanCAP.NormalForms
open Real
def TC (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p : ℝ,
    (∀ x, f p x = 0 ↔ x = 0 ∨ x = a*p/b) ∧
    HasDerivAt (f p) (a*p) 0 ∧ HasDerivAt (f p) (-a*p) (a*p/b) ∧
    (a*p/b = 0 ↔ p = 0)

theorem transcritical (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    TC (fun p x => a*p*x-b*x^2) a b := by
  refine ⟨ha,hb,fun p => ⟨?_,?_,?_,?_⟩⟩
  · intro x
    dsimp only
    rw [show a*p*x-b*x^2=x*(a*p-b*x) by ring,mul_eq_zero]
    rw [eq_div_iff hb.ne']
    constructor <;> rintro (h|h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · convert ((hasDerivAt_id' (0:ℝ)).const_mul (a*p)).sub
      (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul b) using 1 <;> simp
  · have d := hasDerivAt_id' (a*p/b)
    convert (d.const_mul (a*p)).sub ((d.pow 2).const_mul b) using 1 <;>
      simp <;> field_simp <;> ring
  · simp [div_eq_zero_iff,ha.ne',hb.ne']

def PF (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p : ℝ,
    (∀ x, f p x = 0 ↔ x = 0 ∨ (0 < p ∧ (x = √(a*p/b) ∨ x = -√(a*p/b)))) ∧
    HasDerivAt (f p) (a*p) 0 ∧
    (∀ x, x ≠ 0 → f p x = 0 → HasDerivAt (f p) (-2*a*p) x) ∧
    (0 < p → 0 < √(a*p/b))

theorem pitchfork (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    PF (fun p x => a*p*x-b*x^3) a b := by
  refine ⟨ha,hb,fun p => ?_⟩
  have eq (x : ℝ) : a*p*x-b*x^3=x*(a*p-b*x^2) := by ring
  refine ⟨?_,?_,?_,fun h => by positivity⟩
  · intro x
    dsimp only
    rw [eq,mul_eq_zero]
    constructor
    · rintro (e|e)
      · exact Or.inl e
      by_cases hx : x = 0
      · exact Or.inl hx
      have hp : 0 < p := pos_of_mul_pos_right
        (show 0 < a*p by linarith [mul_pos hb (sq_pos_of_ne_zero hx)]) ha.le
      have h : x^2 = (√(a*p/b))^2 := by
        rw [Real.sq_sqrt (by positivity),eq_div_iff hb.ne']
        linarith
      exact Or.inr ⟨hp,eq_or_eq_neg_of_sq_eq_sq _ _ h⟩
    · rintro (h|⟨hp,h⟩)
      · exact Or.inl h
      right
      have k := Real.sq_sqrt (show 0 ≤ a*p/b by positivity)
      rw [eq_div_iff hb.ne'] at k
      rcases h with rfl|rfl <;> linarith
  · convert ((hasDerivAt_id' (0:ℝ)).const_mul (a*p)).sub
      (((hasDerivAt_id' (0:ℝ)).pow 3).const_mul b) using 1 <;> simp
  · intro x hx e
    dsimp only at e
    rw [eq] at e
    have k := (mul_eq_zero.mp e).resolve_left hx
    have d := hasDerivAt_id' x
    convert (d.const_mul (a*p)).sub ((d.pow 3).const_mul b) using 1 <;> simp <;> linarith

def Hopf (f g : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ p : ℝ,
  (∀ x y, f p x y = 0 ∧ g p x y = 0 ↔ x = 0 ∧ y = 0) ∧
  (∀ x y, x*f p x y + y*g p x y = (x^2+y^2)*(a*p-b*(x^2+y^2))) ∧
  (∀ x y : ℝ, HasDerivAt (fun t => f p (t*x) (t*y)) (a*p*x-y) 0 ∧
    HasDerivAt (fun t => g p (t*x) (t*y)) (x+a*p*y) 0) ∧
  (∀ z : ℂ, Spectral.det2 (a*p) (-1) 1 (a*p) z = 0 ↔
    z = ↑(a*p) + Complex.I ∨ z = ↑(a*p) - Complex.I) ∧
  (0 < p → ∃ r : ℝ, 0 < r ∧ r^2 = a*p/b ∧
    ∃ X Y : ℝ → ℝ, X 0 ≠ X π ∧ Function.Periodic X (2*π) ∧ Function.Periodic Y (2*π) ∧
      ∀ t, X t ^ 2 + Y t ^ 2 = r^2 ∧ HasDerivAt X (f p (X t) (Y t)) t ∧
        HasDerivAt Y (g p (X t) (Y t)) t)

theorem hopf (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Hopf (fun p x y => a*p*x-y-b*(x^2+y^2)*x)
      (fun p x y => x+a*p*y-b*(x^2+y^2)*y) a b := by
  refine ⟨ha,hb,fun p => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro x y
    constructor
    · rintro ⟨h,k⟩
      have t : x^2+y^2=0 := by linarith [congrArg (fun u => y*u) h,congrArg (fun u => x*u) k]
      constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]
    · rintro ⟨rfl,rfl⟩; simp
  · intros; ring
  · intro x y
    have dx := (hasDerivAt_id' (0:ℝ)).mul_const x
    have dy := (hasDerivAt_id' (0:ℝ)).mul_const y
    have dr := ((dx.pow 2).add (dy.pow 2)).const_mul b
    constructor
    · convert ((dx.const_mul (a*p)).sub dy).sub (dr.mul dx) using 1 <;> simp [Pi.pow_apply]
    · convert (dx.add (dy.const_mul (a*p))).sub (dr.mul dy) using 1 <;> simp [Pi.pow_apply]
  · intro z
    rw [show Spectral.det2 (a*p) (-1) 1 (a*p) z =
        (z-(↑(a*p)+Complex.I))*(z-(↑(a*p)-Complex.I)) by
          unfold Spectral.det2
          push_cast
          linear_combination Complex.I_sq]
    simp [mul_eq_zero, sub_eq_zero]
  · intro hp
    let r := √(a*p/b)
    have hr : 0 < r := by unfold r; positivity
    have h : r^2 = a*p/b := Real.sq_sqrt (by positivity)
    refine ⟨r,hr,h,fun t => r*cos t,fun t => r*sin t,?_,?_,?_,?_⟩
    · simp; linarith
    · intro t; simp
    · intro t; simp
    · intro t
      have e : (r*cos t)^2+(r*sin t)^2 = r^2 := by
        rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
      rw [eq_div_iff hb.ne'] at h
      refine ⟨e,?_,?_⟩
      · convert (Real.hasDerivAt_cos t).const_mul r using 1; dsimp only; rw [e,← h]; ring
      · convert (Real.hasDerivAt_sin t).const_mul r using 1; dsimp only; rw [e,← h]; ring
end LeanCAP.NormalForms
