import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.M9f3403463b677cbdd69959b30fab532c909b695ca3f4b0eda2fbe6aa73b2d010
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (times (const (8)) (var 0)) (times (times (const (-1)) (var 1)) (exponential (var 0))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((8 : ℝ) / 1)*(x 0))+((((-1 : ℝ) / 1)*(x 1))*(Real.exp (x 0))))]
def scale : Fin 1 → ℕ := ![1]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![115792089237316195423570985008687907853269984665640564039457584007913129639936, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 340780232645581303311292816644807456119901726852087917958542576611403025536878]
  B := ![![14474011154664524427946373126085988481658748083205070504932198000989141204992, -14474011154664524427946373126085988481658748083205070504932198000989141204992, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-42597529080697662913911602080600932014987715856510989744817822076425378192110, 0, 0]]
  r := 95780971304118053647396689196894323976171195136475136

theorem checked : check (augment model 0) witness = true := by decide +kernel

theorem fold :
    ∃! z : Vec 3, z ∈ closedBall (center witness) (dec witness.r) ∧
      sys (augment model 0) z = 0 ∧
      (∀ i, dec (witness.c i - witness.r) ≤ z i ∧ z i ≤ dec (witness.c i + witness.r)) ∧
      Bijective (fderiv ℝ (sys (augment model 0)) z) ∧
      TurnAt (border model 0) (par 1) (base 1 z) (vel 1 z) ∧ original (base 1 z) = 0 := by
  obtain ⟨z,⟨hz,e,b,r,t⟩,u⟩ := Engine.fold (f := model) (k := 0) checked
  refine ⟨z,⟨hz,e,b,r,t,?_⟩,fun y h => u y ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩⟩
  funext i
  apply (sameZeros _ i).mp
  rw [← (matches_auto model 0).primal z i,e]
  rfl
#print axioms fold
end LeanCAP.Input.M9f3403463b677cbdd69959b30fab532c909b695ca3f4b0eda2fbe6aa73b2d010
