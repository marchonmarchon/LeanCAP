import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.M13332310de16f6b32a26e7deef9b466484cfd321d41c63583076a7cc8b51ef80
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (plus (plus (plus (times (const (-9)) (var 0)) (times (const (9)) (var 1))) (times (times (const (-1)) (var 1)) (var 0))) (times (times (const (-1)) (var 1)) (times (times (var 0) (var 0)) (var 0)))) (times (times (const (9)) (var 1)) (times (var 0) (var 0))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![(((((((-9 : ℝ) / 1)*(x 0))+(((9 : ℝ) / 1)*(x 1)))+((((-1 : ℝ) / 1)*(x 1))*(x 0)))+((((-1 : ℝ) / 1)*(x 1))*(((x 0)*(x 0))*(x 0))))+((((9 : ℝ) / 1)*(x 1))*((x 0)*(x 0))))]
def scale : Fin 1 → ℕ := ![1]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![134421812394037114287567604277519860220618176679787293581660976635297570498141, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 65736938777916478699899700987779757068107959422192144063823436353307986582901]
  B := ![![-15922027006134050545590105799264038441583623205830028344277730850421641138650, 18483712844707891527336761376921136798484258250132846550883003806812669031806, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![6291817398113278260360608185672050098794753226200131008193932188637555248995, 0, 0]]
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
end LeanCAP.Input.M13332310de16f6b32a26e7deef9b466484cfd321d41c63583076a7cc8b51ef80
