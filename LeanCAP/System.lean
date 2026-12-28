import LeanCAP.Dot
import LeanCAP.Regular
namespace LeanCAP.Cert
open Fixed Sparse Metric Function
variable {n : ℕ}
theorem op (L : Vec n →L[ℝ] Vec n)
    (h : ∀ i, ∑ j, |L (Formula.axis j) i| ≤ 1/2) : ‖L‖ ≤ 1/2 := by
  apply L.opNorm_le_bound (by norm_num)
  intro z
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)*‖z‖)).mpr
  intro i
  have e : z = ∑ j, z j • Formula.axis j := by
    ext k
    simp [Finset.sum_apply,Formula.axis]
  calc
    ‖L z i‖ = |∑ j, L (Formula.axis j) i * z j| := by
      conv => lhs; rw [e,map_sum,Finset.sum_apply]
      simp [Real.norm_eq_abs,mul_comm]
    _ ≤ ∑ j, |L (Formula.axis j) i * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |L (Formula.axis j) i| * ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,← Real.norm_eq_abs (z j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem verify {F : Sys n} {d : Data n} (h : check F d = true) :
    (∃! x, x ∈ closedBall (center d) (dec d.r) ∧ sys F x = 0) ∧
    ∀ x ∈ closedBall (center d) (dec d.r), Bijective (fderiv ℝ (sys F) x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have ok (k : Fin n) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true h.1.2 k)
  have row (i : Fin n) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true h.2 i)
  have dr : 0 < dec d.r := div_pos (by exact_mod_cast h.1.1) dp
  have df (i : Fin n) := (F i).real.smooth.differentiable (by norm_num)
  apply regularZero _ (mat d) _ _ dr (differentiable_pi.mpr df)
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ dec d.r/4)).mpr
    intro i
    rw [Real.norm_eq_abs,mat_apply]
    have m : Holds (res F d i) (∑ k, dec (d.B i k)*sys F (center d) k) :=
      dot_ok (fun k => box_ok (fun j => exact_ok (d.c j)) (ok k).1)
    apply (mag_ok m).trans
    have a : 4*(mag (res F d i):ℝ) ≤ d.r := by exact_mod_cast of_decide_eq_true (row i).1
    unfold dec
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) dp.le
  · intro x hx
    apply op
    intro i
    have b (j : Fin n) : Holds (defect F d i j)
        ((ContinuousLinearMap.id ℝ (Vec n) - (mat d).comp (fderiv ℝ (sys F) x))
          (Formula.axis j) i) := by
      rw [ContinuousLinearMap.sub_apply,Pi.sub_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,mat_apply]
      apply Holds.sub
      · simpa [Formula.axis] using pt (if i = j then 1 else 0)
      · unfold sys
        rw [fderiv_pi (fun k => df k x)]
        exact dot_ok fun k => jac_ok hx j (all_true (ok k).2 j)
    apply (Finset.sum_le_sum fun j _ => mag_ok (b j)).trans
    have a := of_decide_eq_true (row i).2
    rw [List.sum_ofFn] at a
    have t : 2*(∑ j, (mag (defect F d i j):ℝ)) ≤ D := by exact_mod_cast a
    unfold dec
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ dp]
    linarith
end LeanCAP.Cert
