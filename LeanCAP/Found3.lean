import LeanCAP.Box
open LeanCAP.Box Metric
namespace LeanCAP.Found3
noncomputable section
set_option maxHeartbeats 4000000
def center : V 3 := ![(515/512), (3/512), (1/64)]
def F (x : V 3) : V 3 := ![(1) * x 0 * x 1 * x 2 + (2) * x 0 + (1) * x 1 + (-129/64), (1) * x 0 + (-1) * x 1 + (1) * x 2 * x 2 + (-1), (1) * x 1 * x 1 * x 1 + (1) * x 2 + (-1/64)]
def T (x : V 3) : V 3 := ![(-274878791680/828980622469) * x 0 * x 1 * x 2 + (-4294981120/828980622469) * x 0 * x 1 + (-1610617920/828980622469) * x 0 * x 2 + (10344988672/828980622469) * x 1 * x 1 * x 1 + (181845504/828980622469) * x 1 * x 1 + (-276489409600/828980622469) * x 1 * x 2 + (-279197873204/828980622469) * x 2 * x 2 + (-645475802809/848876157408256), (-274877906944/828980622469) * x 0 * x 1 * x 2 + (-4294967296/828980622469) * x 0 * x 1 + (-1610612736/828980622469) * x 0 * x 2 + (-15560605696/828980622469) * x 1 * x 1 * x 1 + (-273526272/828980622469) * x 1 * x 1 + (-276488519680/828980622469) * x 1 * x 2 + (549780979712/828980622469) * x 2 * x 2 + (-219117286533/424438078704128), (28311552/828980622469) * x 0 * x 1 * x 2 + (442368/828980622469) * x 0 * x 1 + (165888/828980622469) * x 0 * x 2 + (-828979019776/828980622469) * x 1 * x 1 * x 1 + (-14571896832/828980622469) * x 1 * x 1 + (28477440/828980622469) * x 1 * x 2 + (-56625696/828980622469) * x 2 * x 2 + (-15703497/106109519676032)]
theorem row0 : Bound (1/4) (fun x => T x 0) (29180980769925/424438078704128) (470681523968/828980622469) := by
  exact (((((((((((konst (n := 3) (1/4) (-274878791680/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3))).plus (((konst (n := 3) (1/4) (-4294981120/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-1610617920/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus ((((konst (n := 3) (1/4) (10344988672/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (181845504/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-276489409600/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (((konst (n := 3) (1/4) (-279197873204/828980622469)).times (coord (by norm_num) (2 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (konst (n := 3) (1/4) (-645475802809/848876157408256))).relax (by norm_num) (by norm_num)
theorem row1 : Bound (1/4) (fun x => T x 1) (29180980769925/424438078704128) (470681523968/828980622469) := by
  exact (((((((((((konst (n := 3) (1/4) (-274877906944/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3))).plus (((konst (n := 3) (1/4) (-4294967296/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-1610612736/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus ((((konst (n := 3) (1/4) (-15560605696/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-273526272/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-276488519680/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (((konst (n := 3) (1/4) (549780979712/828980622469)).times (coord (by norm_num) (2 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (konst (n := 3) (1/4) (-219117286533/424438078704128))).relax (by norm_num) (by norm_num)
theorem row2 : Bound (1/4) (fun x => T x 2) (29180980769925/424438078704128) (470681523968/828980622469) := by
  exact (((((((((((konst (n := 3) (1/4) (28311552/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3))).plus (((konst (n := 3) (1/4) (442368/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (165888/828980622469)).times (coord (by norm_num) (0 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus ((((konst (n := 3) (1/4) (-828979019776/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (-14571896832/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (1 : Fin 3)))).plus (((konst (n := 3) (1/4) (28477440/828980622469)).times (coord (by norm_num) (1 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (((konst (n := 3) (1/4) (-56625696/828980622469)).times (coord (by norm_num) (2 : Fin 3))).times (coord (by norm_num) (2 : Fin 3)))).plus (konst (n := 3) (1/4) (-15703497/106109519676032))).relax (by norm_num) (by norm_num)
theorem rows (i : Fin 3) : Bound (1/4) (fun x => T x i) (29180980769925/424438078704128) (470681523968/828980622469) := by
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
theorem bridge (z : V 3) : T z = z ↔ F (z + center) = 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · have e : F (z + center) 0 = (65539/32768) * (z 0 - T z 0) + (33283/32768) * (z 1 - T z 1) + (1545/262144) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 1 = (1) * (z 0 - T z 0) + (-1) * (z 1 - T z 1) + (1/32) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
    · have e : F (z + center) 2 = (0) * (z 0 - T z 0) + (27/262144) * (z 1 - T z 1) + (1) * (z 2 - T z 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      simpa using e
  · intro h
    funext i
    fin_cases i
    · have e : T z 0 - z 0 = (-274878791680/828980622469) * (F (z + center) 0) + (-279197873204/828980622469) * (F (z + center) 1) + (10344988672/828980622469) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 1 - z 1 = (-274877906944/828980622469) * (F (z + center) 0) + (549780979712/828980622469) * (F (z + center) 1) + (-15560605696/828980622469) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
    · have e : T z 2 - z 2 = (28311552/828980622469) * (F (z + center) 0) + (-56625696/828980622469) * (F (z + center) 1) + (-828979019776/828980622469) * (F (z + center) 2) := by
        simp [F,T,center]
        all_goals ring
      rw [h] at e
      apply sub_eq_zero.mp; simpa using e
theorem validated : ∃! x, x ∈ closedBall center (1/4) ∧ F x = 0 := by
  apply solve (q := (470681523968/828980622469)) (by norm_num) (by norm_num) (by norm_num) bridge
  intro i
  exact (rows i).relax (by norm_num) le_rfl
end
end LeanCAP.Found3
