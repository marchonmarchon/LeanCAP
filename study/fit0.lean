import LeanCAP.Engine
-- Coordinates: x, t. Pivot: x.
namespace LeanCAP.Input.M1414c3504ce246e3e2c7edbae3418c3cd2253b5492aa63b77058ece60ba428f2
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (times (const (50000)) (const (24913))) (plus (times (const (200)) (times (const (1867)) (var 1))) (plus (times (const (5)) (times (var 0) (plus (times (const (10000)) (const (-42617))) (times (const (-44833)) (var 1))))) (times (times (var 0) (var 0)) (plus (times (const (500000)) (const (1471))) (times (const (33977)) (var 1)))))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![(((24913 : ℝ) / 10000)+((((1867 : ℝ) / 2500000)*(x 1))+(((x 0)*(((-42617 : ℝ) / 10000)+(((-44833 : ℝ) / 100000000)*(x 1))))+(((x 0)*(x 0))*(((1471 : ℝ) / 1000)+(((33977 : ℝ) / 500000000)*(x 1)))))))]
def scale : Fin 1 → ℕ := ![500000000]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![192193913164476982773966035885698755283163042204954819914933104695334026362068, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 323071664012095379557379259523574246770167252266048365941298118454340242890023631]
  B := ![![81804699522410982366943444817219274860749173565833030679103985304971, 69729128365713828070982344831937128323643861596610360925175483201844, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![1219720784815385824284239571631209994743430765737930906065751780255823794, 0, 0]]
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
end LeanCAP.Input.M1414c3504ce246e3e2c7edbae3418c3cd2253b5492aa63b77058ece60ba428f2
