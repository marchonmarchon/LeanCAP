import LeanCAP.BratuRun
import LeanCAP.JetTests
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
open Set Real
namespace LeanCAP.Bratu
open Formula

theorem peakBound : peak ∈ Ioo (3.310914970:ℝ) 3.310914971 := by
  unfold peak
  rw [Real.exp_neg,← div_eq_mul_inv]
  constructor
  · apply (lt_div_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_lt_d9]
  · apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    linarith [Real.exp_one_gt_d9]

/-- Exact rational outward bounds on a neighborhood of the turn. -/
theorem window {x : Space 3} (u : x 0 ∈ I) (p : x 2 ∈ Icc (3:ℝ) 4) :
    fderiv ℝ row.eval x (axis 0) ∈ Icc (-6:ℝ) 15 ∧
    fderiv ℝ row.eval x (axis 1) = -9 ∧
    fderiv ℝ (fderiv ℝ row.eval) x (axis 0) (axis 0) ∈ Icc (-24:ℝ) (-3) := by
  have low : 1 ≤ exp (x 0) := Real.one_le_exp_iff.mpr (by linarith [u.1])
  have half : exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2:ℝ))
    rw [Real.exp_neg] at h
    have l : (1:ℝ)/2 ≤ (exp (1/2))⁻¹ := by linarith
    rw [← one_div,le_div_iff₀ (Real.exp_pos _)] at l
    linarith
  have up : exp (x 0) ≤ 6 := by
    calc
      _ ≤ exp (1+1/2) := Real.exp_le_exp.mpr (by linarith [u.2])
      _ = exp 1 * exp (1/2) := Real.exp_add _ _
      _ ≤ 3*2 := mul_le_mul Real.exp_one_lt_three.le half (Real.exp_pos _).le (by norm_num)
      _ = 6 := by norm_num
  have h := Interval.Has.times (a := ⟨3,4⟩) (b := ⟨1,6⟩)
    (x := x 2) (y := exp (x 0)) p ⟨low,up⟩
  norm_num [Interval.Has,Interval.times,min_def,max_def] at h
  rw [← Formula.deriv,← Formula.deriv,← Formula.second]
  simp [row,diff,eval,axis,mem_Icc]
  constructor <;> constructor <;> linarith
end LeanCAP.Bratu
