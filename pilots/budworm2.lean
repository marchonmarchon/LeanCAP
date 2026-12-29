import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.M428432b195e46c003eaea55f78a6b67b7fb517acda89a84997d33cada2610b7f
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
  c := ![492229843354368383892581416082080935066502057371352690519367943434652253721041, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 48914412972372238650627682589714825541534911886575458996844638230820596122084]
  B := ![![8590734608151356065671510942212342506340066259222443303139078045298379041102, -36519040103013717959740936046348714435895078183782664086322070808437104601839, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![1278513403704618677282159040395089651379703852709237250252990116724653727187, 0, 0]]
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
end LeanCAP.Input.M428432b195e46c003eaea55f78a6b67b7fb517acda89a84997d33cada2610b7f
