import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.M2d32ce56f35321c0bc6d3dd584c3ecb861407c1214623ba80ac9a066ef43109d
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (times (const (20)) (times (times (var 0) (var 0)) (plus (const (1)) (times (const (-1)) (var 0))))) (times (times (const (-1)) (times (var 1) (var 1))) (plus (const (-1)) (times (const (20)) (var 0)))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((x 0)*(x 0))*(((1 : ℝ) / 1)+(((-1 : ℝ) / 1)*(x 0))))+((((-1 : ℝ) / 1)*((x 1)*(x 1)))*(((-1 : ℝ) / 20)+(x 0))))]
def scale : Fin 1 → ℕ := ![20]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![54215060845334749569598425408117012992329313290725500083682925509682326208238, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 61135356868419521078165580567444327730615425091258010944672324986942864447599]
  B := ![![17106638873536587303188655280530655394943406425469119489063260693750706398188, -7154174348995455184246028372095664162124290999053371938403820738482723603251, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-13110235847544404440248827035762721192727113058357596800157938970134729527614, 0, 0]]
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
end LeanCAP.Input.M2d32ce56f35321c0bc6d3dd584c3ecb861407c1214623ba80ac9a066ef43109d
