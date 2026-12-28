import LeanCAP.Box
open LeanCAP.Box Metric
namespace LeanCAP.Discovered
noncomputable section
set_option maxHeartbeats 4000000
def center : V 2 := ![(46341/65536), (46341/65536)]
def F (x : V 2) : V 2 := ![(1) * x 0 * x 0 + (1) * x 1 * x 1 + (-1), (1) * x 0 + (-1) * x 1]
def T (x : V 2) : V 2 := ![(-16384/46341) * x 0 * x 0 + (-16384/46341) * x 1 * x 1 + (-4633/6074007552), (-16384/46341) * x 0 * x 0 + (-16384/46341) * x 1 * x 1 + (-4633/6074007552)]
theorem row0 : Bound (1/2) (fun x => T x 0) (1073746457/6074007552) (32768/46341) := by
  exact (((((konst (n := 2) (1/2) (-16384/46341)).times (coord (by norm_num) (0 : Fin 2))).times (coord (by norm_num) (0 : Fin 2))).plus (((konst (n := 2) (1/2) (-16384/46341)).times (coord (by norm_num) (1 : Fin 2))).times (coord (by norm_num) (1 : Fin 2)))).plus (konst (n := 2) (1/2) (-4633/6074007552))).relax (by norm_num) (by norm_num)
theorem row1 : Bound (1/2) (fun x => T x 1) (1073746457/6074007552) (32768/46341) := by
  exact (((((konst (n := 2) (1/2) (-16384/46341)).times (coord (by norm_num) (0 : Fin 2))).times (coord (by norm_num) (0 : Fin 2))).plus (((konst (n := 2) (1/2) (-16384/46341)).times (coord (by norm_num) (1 : Fin 2))).times (coord (by norm_num) (1 : Fin 2)))).plus (konst (n := 2) (1/2) (-4633/6074007552))).relax (by norm_num) (by norm_num)
theorem rows (i : Fin 2) : Bound (1/2) (fun x => T x i) (1073746457/6074007552) (32768/46341) := by
  fin_cases i
  · exact row0
  · exact row1
theorem bridge (z : V 2) : T z = z ↔ F (z + center) = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · have e : F (z + center) 0 = (46341/32768) * (z 0 - T z 0) + (46341/32768) * (z 1 - T z 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 1 = (1) * (z 0 - T z 0) + (-1) * (z 1 - T z 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
  · intro h
    funext i
    fin_cases i
    · have e : T z 0 - z 0 = (-16384/46341) * (F (z + center) 0) + (-1/2) * (F (z + center) 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 1 - z 1 = (-16384/46341) * (F (z + center) 0) + (1/2) * (F (z + center) 1) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
theorem validated : ∃! x, x ∈ closedBall center (1/2) ∧ F x = 0 := by
  apply solve (q := (32768/46341)) (by norm_num) (by norm_num) (by norm_num) bridge
  intro i
  exact (rows i).relax (by norm_num) le_rfl
end
end LeanCAP.Discovered
