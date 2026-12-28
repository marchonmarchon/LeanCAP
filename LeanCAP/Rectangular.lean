import LeanCAP.Box
open LeanCAP.Box Metric
namespace LeanCAP.Rectangular
noncomputable section
set_option maxHeartbeats 4000000
def center : V 4 := ![(0), (0), (0), (0)]
def F (x : V 4) : V 2 := ![(1) * x 0 * x 1 * x 2 * x 3 + (-1/3) * x 0, (2) * x 3 * x 3 * x 3 * x 3]
def T (x : V 4) : V 2 := ![(1) * x 0 * x 1 * x 2 * x 3 + (-1/3) * x 0, (2) * x 3 * x 3 * x 3 * x 3]
theorem row0 : Bound (1/2) (fun x => T x 0) (1) (2) := by
  exact ((((((konst (n := 4) (1/2) (1)).times (coord (by norm_num) (0 : Fin 4))).times (coord (by norm_num) (1 : Fin 4))).times (coord (by norm_num) (2 : Fin 4))).times (coord (by norm_num) (3 : Fin 4))).plus ((konst (n := 4) (1/2) (-1/3)).times (coord (by norm_num) (0 : Fin 4)))).relax (by norm_num) (by norm_num)
theorem row1 : Bound (1/2) (fun x => T x 1) (1) (2) := by
  exact (((((konst (n := 4) (1/2) (2)).times (coord (by norm_num) (3 : Fin 4))).times (coord (by norm_num) (3 : Fin 4))).times (coord (by norm_num) (3 : Fin 4))).times (coord (by norm_num) (3 : Fin 4))).relax (by norm_num) (by norm_num)
theorem rows (i : Fin 2) : Bound (1/2) (fun x => T x i) (1) (2) := by
  fin_cases i
  · exact row0
  · exact row1
theorem bounds (i : Fin 2) : Bound (1/2) (fun x => F (x + center) i) (1) (2) := by
  have e : (fun x => F (x + center) i) = (fun x => T x i) := by
    funext x; fin_cases i <;> simp [F,T,center] <;> ring
  rw [e]; exact rows i
end
end LeanCAP.Rectangular
