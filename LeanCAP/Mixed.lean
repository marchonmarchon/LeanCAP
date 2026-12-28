import LeanCAP.Box
open LeanCAP.Box Metric
namespace LeanCAP.Mixed
noncomputable section
set_option maxHeartbeats 4000000
def center : V 3 := ![(1), (0), (0)]
def F (x : V 3) : V 3 := ![(1) * x 0 * x 1 * x 2 + (2) * x 0 + (1) * x 1 + (-129/64), (1) * x 0 + (-1) * x 1 + (1) * x 2 * x 2 + (-1), (1) * x 1 * x 1 * x 1 + (1) * x 2 + (-1/64)]
def T (x : V 3) : V 3 := ![(-1/3) * x 0 * x 1 * x 2 + (-1/3) * x 1 * x 2 + (-1/3) * x 2 * x 2 + (1/192), (-1/3) * x 0 * x 1 * x 2 + (-1/3) * x 1 * x 2 + (2/3) * x 2 * x 2 + (1/192), (-1) * x 1 * x 1 * x 1 + (1/64)]
theorem row0 : Bound (1/16) (fun x => T x 0) (1/16) (1/4) := by
  exact (((((((konst (n := 3) (1/16) (-1/3)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3))).plus (((konst (n := 3) (1/16) (-1/3)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (((konst (n := 3) (1/16) (-1/3)).times (coord (by norm_num) (2 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (konst (n := 3) (1/16) (1/192))).relax (by norm_num) (by norm_num)
theorem row1 : Bound (1/16) (fun x => T x 1) (1/16) (1/4) := by
  exact (((((((konst (n := 3) (1/16) (-1/3)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3))).plus (((konst (n := 3) (1/16) (-1/3)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (((konst (n := 3) (1/16) (2/3)).times (coord (by norm_num) (2 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (konst (n := 3) (1/16) (1/192))).relax (by norm_num) (by norm_num)
theorem row2 : Bound (1/16) (fun x => T x 2) (1/16) (1/4) := by
  exact (((((konst (n := 3) (1/16) (-1)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).plus (konst (n := 3) (1/16) (1/64))).relax (by norm_num) (by norm_num)
theorem rows (i : Fin 3) : Bound (1/16) (fun x => T x i) (1/16) (1/4) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
theorem bridge (z : V 3) : T z = z ↔ F (z + center) = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · have e : F (z + center) 0 = (2) * (z 0 - T z 0) + (1) * (z 1 - T z 1) + (0) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 1 = (1) * (z 0 - T z 0) + (-1) * (z 1 - T z 1) + (0) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 2 = (0) * (z 0 - T z 0) + (0) * (z 1 - T z 1) + (1) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
  · intro h
    funext i
    fin_cases i
    · have e : T z 0 - z 0 = (-1/3) * (F (z + center) 0) + (-1/3) * (F (z + center) 1) + (0) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 1 - z 1 = (-1/3) * (F (z + center) 0) + (2/3) * (F (z + center) 1) + (0) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 2 - z 2 = (0) * (F (z + center) 0) + (0) * (F (z + center) 1) + (-1) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
theorem validated : ∃! x, x ∈ closedBall center (1/16) ∧ F x = 0 := by
  apply solve (q := (1/4)) (by norm_num) (by norm_num) (by norm_num) bridge
  intro i
  exact (rows i).relax (by norm_num) le_rfl
end
end LeanCAP.Mixed
