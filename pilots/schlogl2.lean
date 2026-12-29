import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.Madbbb2425bb01466d2c181161ec2243451f0647060257cd381f6b8dfed56532a
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (plus (plus (const (16)) (times (const (-245)) (times (times (var 0) (var 0)) (var 0)))) (times (const (570)) (times (var 0) (var 0)))) (times (times (const (-16000)) (var 1)) (var 0)))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![(((((16 : ℝ) / 1)+(((-245 : ℝ) / 1)*(((x 0)*(x 0))*(x 0))))+(((570 : ℝ) / 1)*((x 0)*(x 0))))+((((-16000 : ℝ) / 1)*(x 1))*(x 0)))]
def scale : Fin 1 → ℕ := ![1]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![131777630506317606378534372702889739099339209868392216592750573669970834634993, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 2499907601017260892291265656572873480155447811283813004411903487125529260167]
  B := ![![190914308333464527139132332362586442622340364118629073669493329683772246082, -217270759579910598676434662649738240060167872175026014661391150743049573257, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-6359106567644938694734255950110416768686172312628193598063912234548907010, 0, 0]]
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
end LeanCAP.Input.Madbbb2425bb01466d2c181161ec2243451f0647060257cd381f6b8dfed56532a
