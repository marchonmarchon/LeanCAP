import LeanCAP.Engine
-- Coordinates: x, y, p. Pivot: x.
namespace LeanCAP.Input.M92ebd37c6fde7ce58adff3132b8e37c106221ebedd45eca7ca43f9524a8651ed
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 2 := ![(plus (plus (var 0) (times (const (-1)) (var 1))) (times (const (-1)) (times (times (var 0) (var 0)) (var 0)))), (plus (plus (var 0) (times (const (-1)) (var 2))) (times (const (-2)) (var 1)))]
noncomputable def original (x : Vec 3) : Vec 2 :=
  ![(((x 0)+(((-1 : ℝ) / 1)*(x 1)))+(((-1 : ℝ) / 1)*(((x 0)*(x 0))*(x 0)))), (((x 0)+(((-1 : ℝ) / 1)*(x 2)))+(((-2 : ℝ) / 1)*(x 1)))]
def scale : Fin 2 → ℕ := ![1, 1]

theorem translation (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 5 where
  c := ![-47271922480373408755945996087915228413805558744490708473177946613118599332136, -39393268733644507296621663406596023678171298953742257060981622177598832776780, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 57896044618658097711785492504343953926634992332820282019728792003956564819968, 31514614986915605837297330725276818942537039162993805648785297742079066221424]
  B := ![![0, 0, 47271922480373408755945996087915228413805558744490708473177946613118599332136, -23635961240186704377972998043957614206902779372245354236588973306559299666068, 0], ![-115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 23635961240186704377972998043957614206902779372245354236588973306559299666068, -11817980620093352188986499021978807103451389686122677118294486653279649833034, 0], ![0, 0, 0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![0, 0, 0, -57896044618658097711785492504343953926634992332820282019728792003956564819968, 57896044618658097711785492504343953926634992332820282019728792003956564819968], ![231584178474632390847141970017375815706539969331281128078915168015826259279872, -115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, 0, 0]]
  r := 95780971304118053647396689196894323976171195136475136

theorem checked : check (augment model 0) witness = true := by decide +kernel

theorem fold :
    ∃! z : Vec 5, z ∈ closedBall (center witness) (dec witness.r) ∧
      sys (augment model 0) z = 0 ∧
      (∀ i, dec (witness.c i - witness.r) ≤ z i ∧ z i ≤ dec (witness.c i + witness.r)) ∧
      Bijective (fderiv ℝ (sys (augment model 0)) z) ∧
      TurnAt (border model 0) (par 2) (base 2 z) (vel 2 z) ∧ original (base 2 z) = 0 := by
  obtain ⟨z,⟨hz,e,b,r,t⟩,u⟩ := Engine.fold (f := model) (k := 0) checked
  refine ⟨z,⟨hz,e,b,r,t,?_⟩,fun y h => u y ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩⟩
  funext i
  apply (sameZeros _ i).mp
  rw [← (matches_auto model 0).primal z i,e]
  rfl
#print axioms fold
end LeanCAP.Input.M92ebd37c6fde7ce58adff3132b8e37c106221ebedd45eca7ca43f9524a8651ed
