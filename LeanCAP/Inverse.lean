import LeanCAP.Tube
import Mathlib.Analysis.Normed.Operator.Banach
open Function
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace E] [CompleteSpace Y]

theorem invert (D : E →L[ℝ] Y) (h : Bijective D) :
    ∃ e : E ≃L[ℝ] Y, e.toContinuousLinearMap = D := by
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2),rfl⟩

theorem inverseBound (D : E →L[ℝ] Y) (B : Y →L[ℝ] E) (inj : Injective B)
    (q : NNReal) (small : q < 1)
    (defect : ‖ContinuousLinearMap.id ℝ E - B.comp D‖ ≤ (q:ℝ)) :
    ∃ e : E ≃L[ℝ] Y, e.toContinuousLinearMap = D ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ ‖B‖ / (1-(q:ℝ)) := by
  let R := ContinuousLinearMap.id ℝ E - B.comp D
  have pos : 0 < 1-(q:ℝ) := sub_pos.mpr (show (q:ℝ) < 1 from small)
  have est (x : E) : ‖R x‖ ≤ (q:ℝ)*‖x‖ :=
    (R.le_opNorm x).trans (mul_le_mul_of_nonneg_right defect (norm_nonneg _))
  have bd (x : E) : ‖x‖ ≤ ‖B‖ / (1-(q:ℝ)) * ‖D x‖ := by
    have eq : R x + B (D x) = x := sub_add_cancel _ _
    have t := norm_add_le (R x) (B (D x))
    rw [eq] at t
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [est x,B.le_opNorm (D x)]
  have hi : Injective D := by
    intro x y h
    have k := bd (x-y)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at k
    exact sub_eq_zero.mp (norm_le_zero_iff.mp k)
  have sur : Surjective D := by
    intro y
    let T := fun x => R x + B y
    have con : ContractingWith q T := by
      refine ⟨small,LipschitzWith.of_dist_le_mul ?_⟩
      intro x z
      unfold T
      rw [dist_add_right,dist_eq_norm,← map_sub,dist_eq_norm]
      exact est _
    let x := con.fixedPoint T
    have a : x - B (D x) + B y = x := con.fixedPoint_isFixedPt
    refine ⟨x,inj ?_⟩
    exact add_left_cancel ((sub_add_cancel x (B (D x))).trans a.symm)
  obtain ⟨e,he⟩ := invert D ⟨hi,sur⟩
  refine ⟨e,he,e.symm.toContinuousLinearMap.opNorm_le_bound (div_nonneg (norm_nonneg _) pos.le) ?_⟩
  intro y
  have t := bd (e.symm y)
  rw [← he,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply] at t
  exact t
end LeanCAP
