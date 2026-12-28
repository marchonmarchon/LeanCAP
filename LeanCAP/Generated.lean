import LeanCAP.Polynomial
namespace LeanCAP.Imported
open LeanCAP.Implicit

theorem left : Check (poly 4 (1/1)) (1/6) (1/16) ((1/8)*(1/2:ℝ)^3) (1/2) := by
  apply polyCheck <;> norm_num [slopeAt]

theorem leftPrevious : (1-(1/2))*(1/16) ≤ (1/8)*(1/2:ℝ)^2 := by
  norm_num

theorem right : Check (poly 4 (1/1)) (1/6) (1/16) ((3/16)*(1/2:ℝ)^3) (1/2) := by
  apply polyCheck <;> norm_num [slopeAt]

theorem rightPrevious : (1-(1/2))*(1/16) ≤ (3/16)*(1/2:ℝ)^2 := by
  norm_num

theorem validated : Trace (poly 4 (1/1)) (1/16) ((1/8)*(1/2:ℝ)^3) ((3/16)*(1/2:ℝ)^3) :=
  polyRun (by norm_num) (by norm_num) left right
end LeanCAP.Imported
