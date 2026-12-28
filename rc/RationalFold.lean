import LeanCAP.Engine
-- Coordinates: x, y, p. Pivot: x.
namespace LeanCAP.Input.M1e82f3c54556f58de30db540238640a45e93b89c40cf25e0c1c5aa3198852557
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 2 := ![(plus (var 0) (var 1)), (plus (times (const (3)) (plus (times (var 0) (var 0)) (times (var 1) (plus (var 0) (var 1))))) (plus (times (const (3)) (var 2)) (const (-2))))]
noncomputable def original (x : Vec 3) : Vec 2 :=
  ![((x 0)+(x 1)), ((((x 0)*(x 0))+((x 1)*((x 0)+(x 1))))+((x 2)+((-2 : ℝ) / 3)))]
def scale : Fin 2 → ℕ := ![1, 3]

theorem translation (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 3) (i : Fin 2) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 5 where
  c := ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936, -115792089237316195423570985008687907853269984665640564039457584007913129639936, 77194726158210796949047323339125271902179989777093709359638389338608753093291]
  B := ![![57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, 19298681539552699237261830834781317975544997444273427339909597334652188273323, 0], ![57896044618658097711785492504343953926634992332820282019728792003956564819968, 0, 0, -19298681539552699237261830834781317975544997444273427339909597334652188273323, 0], ![0, 0, 0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 0, -115792089237316195423570985008687907853269984665640564039457584007913129639936], ![0, 38597363079105398474523661669562635951089994888546854679819194669304376546645, 0, 0, 0]]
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
end LeanCAP.Input.M1e82f3c54556f58de30db540238640a45e93b89c40cf25e0c1c5aa3198852557
