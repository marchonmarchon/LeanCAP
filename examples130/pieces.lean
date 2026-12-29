import LeanCAP.Classification
open LeanCAP.Classification Set
namespace GlobalCheck
set_option maxHeartbeats 4000000
theorem eq0 (x : ℝ) : (((1)*x^1 + (2)*x^0) ≠ 0 ∧ ((1)*x^3 + (4)*x^2 + (5)*x^1 + (2)*x^0) / ((1)*x^1 + (2)*x^0) = (0)) ↔ ((1)*x^1 + (1)*x^0) = 0 := by
  exact reduceRational (v := ((1)*x^2 + (3)*x^1 + (2)*x^0)) (k := ((1)*x^3 + (5)*x^2 + (8)*x^1 + (4)*x^0)) (m := 3)
    (s := ((-1)*x^0)) (t := ((1)*x^0)) (by ring) (by ring) (by ring)
theorem eq1 (x : ℝ) : (((1)*x^0) ≠ 0 ∧ ((1)*x^3 + (-2)*x^1) / ((1)*x^0) = (0)) ↔ ((1)*x^3 + (-2)*x^1) = 0 := by
  exact reduceRational (v := ((1)*x^0)) (k := ((1)*x^6 + (-4)*x^4 + (4)*x^2)) (m := 3)
    (s := ((0)*x^0)) (t := ((1)*x^0)) (by ring) (by ring) (by ring)
def holds (x : ℝ) : Prop := if x < (0) then (((1)*x^1 + (2)*x^0) ≠ 0 ∧ ((1)*x^3 + (4)*x^2 + (5)*x^1 + (2)*x^0) / ((1)*x^1 + (2)*x^0) = (0)) else ((((1)*x^0) ≠ 0 ∧ ((1)*x^3 + (-2)*x^1) / ((1)*x^0) = (0)))
theorem cell11 : (cell holds (-3) (0)).encard = 1 := by
  apply oneCell (a := (-3)) (b := (0)) holds (fun x => ((1)*x^1 + (1)*x^0)) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · intro x l u
    unfold holds
    rw [if_pos (show x < (0) by linarith), eq0]
    all_goals constructor <;> intro e <;> linarith
  · intro x y l t u
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    have t' := sub_pos.mpr t
    have e : ((1)*y^1 + (1)*y^0) - ((1)*x^1 + (1)*x^0) = (y-x)*((1)) := by ring
    rw [e]
    positivity
theorem cell24 : (cell holds (0) (3/4)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [if_neg (show ¬ x < (0) by linarith), eq1]
  intro e
  have w : 0 < (((23/9)*(x-(0))^3 + (64/9)*(x-(0))^2*((3/4)-x)^1 + (32/9)*(x-(0))^1*((3/4)-x)^2) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((23/9)*(x-(0))^3 + (64/9)*(x-(0))^2*((3/4)-x)^1 + (32/9)*(x-(0))^1*((3/4)-x)^2) : ℝ) = ((-1)*x^3 + (2)*x^1) := by ring
  linarith
theorem cell36 : (cell holds (3/4) (9/8)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [if_neg (show ¬ x < (0) by linarith), eq1]
  intro e
  have w : 0 < (((47/3)*(x-(3/4))^3 + (538/9)*(x-(3/4))^2*((9/8)-x)^1 + (572/9)*(x-(3/4))^1*((9/8)-x)^2 + (184/9)*((9/8)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((47/3)*(x-(3/4))^3 + (538/9)*(x-(3/4))^2*((9/8)-x)^1 + (572/9)*(x-(3/4))^1*((9/8)-x)^2 + (184/9)*((9/8)-x)^3) : ℝ) = ((-1)*x^3 + (2)*x^1) := by ring
  linarith
theorem cell48 : (cell holds (9/8) (3/2)).encard = 1 := by
  apply oneCell (a := (9/8)) (b := (3/2)) holds (fun x => ((1)*x^3 + (-2)*x^1)) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · intro x l u
    unfold holds
    rw [if_neg (show ¬ x < (0) by linarith), eq1]
    all_goals constructor <;> intro e <;> linarith
  · intro x y l t u
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    have t' := sub_pos.mpr t
    have e : ((1)*y^3 + (-2)*y^1) - ((1)*x^3 + (-2)*x^1) = (y-x)*((304/9)*(x-(9/8))^2 + (500/9)*(x-(9/8))^1*(y-x)^1 + (392/9)*(x-(9/8))^1*((3/2)-y)^1 + (205/9)*(y-x)^2 + (311/9)*(y-x)^1*((3/2)-y)^1 + (115/9)*((3/2)-y)^2) := by ring
    rw [e]
    positivity
theorem cell61 : (cell holds (3/4) (3/2)).encard = 1 := by
  classical
  rw [splitCell (a := (3/4)) (b := (3/2)) holds (m := (9/8)) (by norm_num) (by norm_num), cell36, cell48, atPoint]
  norm_num [holds]
theorem cell65 : (cell holds (0) (3/2)).encard = 1 := by
  classical
  rw [splitCell (a := (0)) (b := (3/2)) holds (m := (3/4)) (by norm_num) (by norm_num), cell24, cell61, atPoint]
  norm_num [holds]
theorem cell69 : (cell holds (3/2) (3)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [if_neg (show ¬ x < (0) by linarith), eq1]
  intro e
  have w : 0 < (((56/9)*(x-(3/2))^3 + (68/9)*(x-(3/2))^2*((3)-x)^1 + (22/9)*(x-(3/2))^1*((3)-x)^2 + (1/9)*((3)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((56/9)*(x-(3/2))^3 + (68/9)*(x-(3/2))^2*((3)-x)^1 + (22/9)*(x-(3/2))^1*((3)-x)^2 + (1/9)*((3)-x)^3) : ℝ) = ((1)*x^3 + (-2)*x^1) := by ring
  linarith
theorem cell81 : (cell holds (0) (3)).encard = 1 := by
  classical
  rw [splitCell (a := (0)) (b := (3)) holds (m := (3/2)) (by norm_num) (by norm_num), cell65, cell69, atPoint]
  norm_num [holds]
theorem cell85 : (cell holds (-3) (3)).encard = 3 := by
  classical
  rw [splitCell (a := (-3)) (b := (3)) holds (m := (0)) (by norm_num) (by norm_num), cell11, cell81, atPoint]
  norm_num [holds]
theorem result : {x : ℝ | (-3) ≤ x ∧ x ≤ (3) ∧ holds x}.encard = 3 := by
  classical
  rw [closedCount (a := (-3)) (b := (3)) holds (by norm_num), cell85, atPoint, atPoint]
  norm_num [holds]
#print axioms result
end GlobalCheck
