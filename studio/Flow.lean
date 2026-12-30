import LeanCAP.Dynamics
import Mathlib.Analysis.ODE.PicardLindelof

noncomputable section
namespace LeanCAP.Flow
open Real Set Metric ODE
open scoped NNReal

/-- Retain the tube of the Picard fixed point as part of the conclusion. -/
theorem enclosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {lo hi : ℝ} {t₀ : Icc lo hi} {c x : E} {a r L K : ℝ≥0}
    (hf : IsPicardLindelof f t₀ c a r L K) (hx : x ∈ closedBall c r) :
    ∃ y : ℝ → E, y t₀ = x ∧ ∀ t ∈ Icc lo hi,
      y t ∈ closedBall c a ∧ HasDerivWithinAt y (f t (y t)) (Icc lo hi) t := by
  obtain ⟨u, hu⟩ := FunSpace.exists_isFixedPt_next hf hx
  refine ⟨u.compProj, by rw [FunSpace.compProj_val, ← hu, FunSpace.next_apply₀],
    fun t ht => ⟨u.compProj_mem_closedBall hf.mul_max_le, ?_⟩⟩
  apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    u.continuous_compProj.continuousOn (fun _ _ => u.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hu]
  rw [FunSpace.compProj_of_mem ht', FunSpace.next_apply]

/-- Cubic flip normal form. The period-two multiplier is computed by composition. -/
def flipMap (a x : ℝ) := x^3 - (1+a)*x

theorem flipPair (a : ℝ) (ha : 0 < a) (hu : a < 1) :
    ∃ x : ℝ, 0 < x ∧ x^2=a ∧ flipMap a x = -x ∧ flipMap a (-x) = x ∧
      HasDerivAt (flipMap a ∘ flipMap a) ((2*a-1)^2) x ∧ |(2*a-1)^2| < 1 := by
  let x := √a
  have h : x^2=a := Real.sq_sqrt ha.le
  have e : flipMap a x = -x := by unfold flipMap; rw [← h]; ring
  have d (z : ℝ) (hz : z^2=a) : HasDerivAt (flipMap a) (2*a-1) z := by
    unfold flipMap
    convert ((hasDerivAt_id' z).pow 3).sub ((hasDerivAt_id' z).const_mul (1+a)) using 1 <;>
      simp <;> rw [hz] <;> ring
  refine ⟨x,Real.sqrt_pos.mpr ha,h,e,?_,?_,?_⟩
  · unfold flipMap; rw [← h]; ring
  · rw [sq]
    exact (d (flipMap a x) (by rw [e,neg_sq,h])).comp x (d x h)
  · rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_pos ha (sub_pos.mpr hu)]

/-- Rotation with cubic radial correction. Invariant circle and transverse multiplier. -/
def radiusMap (a s : ℝ) := s*(1+a-s)^2

theorem invariantCircle (a c d : ℝ) (ha : 0 < a) (hu : a < 1)
    (rot : c^2+d^2=1) :
    (∀ x y : ℝ, ((1+a-(x^2+y^2))*(c*x-d*y))^2 +
      ((1+a-(x^2+y^2))*(d*x+c*y))^2 = radiusMap a (x^2+y^2)) ∧
    radiusMap a a = a ∧ HasDerivAt (radiusMap a) (1-2*a) a ∧ |1-2*a| < 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    unfold radiusMap
    linear_combination (x^2+y^2)*(1+a-(x^2+y^2))^2 * rot
  · unfold radiusMap; ring
  · unfold radiusMap
    convert (hasDerivAt_id' a).mul (((hasDerivAt_id' a).const_sub (1+a)).pow 2) using 1 <;>
      simp <;> ring
  · rw [abs_lt]; constructor <;> linarith

/-- Exact flow in reciprocal squared radius for the sheared Stuart-Landau family. -/
def defect (a b : ℝ) (X Y : ℝ → ℝ) (t : ℝ) :=
    (a/(X t^2+Y t^2)-b)*exp (2*a*t)

theorem basin (a b : ℝ) (w X Y : ℝ → ℝ) (D : Set ℝ) (conv : Convex ℝ D)
    (pos : ∀ t ∈ D, 0 < X t^2+Y t^2)
    (dx : ∀ t ∈ D, HasDerivAt X (Dynamics.fx a b (fun _ => 1) w (X t) (Y t)) t)
    (dy : ∀ t ∈ D, HasDerivAt Y (Dynamics.fy a b (fun _ => 1) w (X t) (Y t)) t)
    {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    defect a b X Y u = defect a b X Y v := by
  have dd (t : ℝ) (ht : t ∈ D) : HasDerivAt (defect a b X Y) 0 t := by
    have h := (pos t ht).ne'
    have ds := ((dx t ht).pow 2).add ((dy t ht).pow 2)
    unfold defect
    convert (((hasDerivAt_const t a).div ds h).sub_const b).mul
      (((hasDerivAt_id' t).const_mul (2*a)).exp) using 1 <;>
      simp [Dynamics.fx,Dynamics.fy] <;> field_simp <;> ring
  have hc : ContinuousOn (defect a b X Y) D :=
    fun t ht => (dd t ht).continuousAt.continuousWithinAt
  have m := monotoneOn_of_hasDerivWithinAt_nonneg conv hc
    (f' := fun _ => 0) (fun t ht => (dd t (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ => le_rfl)
  have n := antitoneOn_of_hasDerivWithinAt_nonpos conv hc
    (f' := fun _ => 0) (fun t ht => (dd t (interior_subset ht)).hasDerivWithinAt)
    (fun _ _ => le_rfl)
  rcases le_total u v with h|h
  · exact le_antisymm (m hu hv h) (n hu hv h)
  · exact le_antisymm (n hv hu h) (m hv hu h)

end LeanCAP.Flow
