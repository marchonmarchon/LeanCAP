import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.M0506c29efe357c73f5acf7d9a769d1187899b085cdf963b458a76ee555ed0aed
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (plus (plus (plus (const (15)) (times (const (-45)) (var 0))) (times (const (36)) (times (var 0) (var 0)))) (times (times (const (-15)) (var 1)) (times (times (var 0) (var 0)) (var 0)))) (times (times (const (5)) (var 1)) (times (var 0) (var 0))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((((15 : ℝ) / 1)+(((-45 : ℝ) / 1)*(x 0)))+(((36 : ℝ) / 1)*((x 0)*(x 0))))+((((-15 : ℝ) / 1)*(x 1))*(((x 0)*(x 0))*(x 0))))+((((5 : ℝ) / 1)*(x 1))*((x 0)*(x 0))))]
def scale : Fin 1 → ℕ := ![1]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![176988783222105862162322901063592526642811678685156300151937141107845850148642, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 83835000832037544831824734834564313021616537193219076828239149805438061521719]
  B := ![![12200632085465354169203006710541251066603302443530933431061273692417553056541, -5687494853203701171682231802422612535724455580693824166001196277924216394526, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-2764544899488906695313049347514543883680579629892733339652824362050209038774, 0, 0]]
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
end LeanCAP.Input.M0506c29efe357c73f5acf7d9a769d1187899b085cdf963b458a76ee555ed0aed
