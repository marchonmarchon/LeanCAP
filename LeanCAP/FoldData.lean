import LeanCAP.Box
open LeanCAP.Box Metric
namespace LeanCAP.FoldData
noncomputable section
set_option maxHeartbeats 4000000
def center : V 2 := ![(0), (0)]
def F (x : V 2) : V 2 := ![(1) * x 0, (-1) * x 0 * x 0 + (-1) * x 0 * x 1 + (-1) * x 1 * x 1 + (1) * x 1]
def T (x : V 2) : V 2 := ![(0), (1) * x 0 * x 0 + (1) * x 0 * x 1 + (1) * x 1 * x 1]
theorem row0 : Bound (1/8) (fun x => T x 0) (1/8) (3/4) := by
  exact (konst (n := 2) (1/8) (0)).relax (by norm_num) (by norm_num)
theorem row1 : Bound (1/8) (fun x => T x 1) (1/8) (3/4) := by
  exact (((((konst (n := 2) (1/8) (1)).times (coord (by norm_num) (0 : Fin 2))).times (coord (by norm_num) (0 : Fin 2))).plus (((konst (n := 2) (1/8) (1)).times (coord (by norm_num) (0 : Fin 2))).times (coord (by norm_num) (1 : Fin 2)))).plus (((konst (n := 2) (1/8) (1)).times (coord (by norm_num) (1 : Fin 2))).times (coord (by norm_num) (1 : Fin 2)))).relax (by norm_num) (by norm_num)
theorem rows (i : Fin 2) : Bound (1/8) (fun x => T x i) (1/8) (3/4) := by
  fin_cases i
  · exact row0
  · exact row1
theorem bridge (z : V 2) : T z = z ↔ F (z + center) = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · have e : F (z + center) 0 = (1) * (z 0 - T z 0) + (0) * (z 1 - T z 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 1 = (0) * (z 0 - T z 0) + (1) * (z 1 - T z 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
  · intro h
    funext i
    fin_cases i
    · have e : T z 0 - z 0 = (-1) * (F (z + center) 0) + (0) * (F (z + center) 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 1 - z 1 = (0) * (F (z + center) 0) + (-1) * (F (z + center) 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
theorem validated : ∃! x, x ∈ closedBall center (1/8) ∧ F x = 0 := by
  apply solve (q := (3/4)) (by norm_num) (by norm_num) (by norm_num) bridge
  intro i
  exact (rows i).relax (by norm_num) le_rfl
end
end LeanCAP.FoldData
