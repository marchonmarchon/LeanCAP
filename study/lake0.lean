import LeanCAP.Engine
-- Coordinates: x, t. Pivot: x.
namespace LeanCAP.Input.M0f83d6fbc65fecd8080e378dffe06ce4e897b0c9fe02ea674ee98746ce34676a
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (times (const (9375000000)) (times (const (19)) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (var 0)))))))))) (times (plus (const (429981696)) (times (const (390625)) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (times (var 0) (var 0)))))))))) (plus (times (const (1200)) (const (69))) (plus (times (const (6000)) (times (const (-17)) (var 0))) (times (const (23)) (var 1))))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((19 : ℝ) / 5)*((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*(x 0)))))))))+((((429981696 : ℝ) / 390625)+((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*((x 0)*(x 0)))))))))*(((69 : ℝ) / 100)+((((-17 : ℝ) / 20)*(x 0))+(((23 : ℝ) / 120000)*(x 1))))))]
def scale : Fin 1 → ℕ := ![46875000000]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![191633349401973959692429827005469604398468597349868754745341038779443213567184, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 321337926833658399642327015565827091269354615623107235210241489483438526694174825]
  B := ![![-157087961749783682487322370908266658723553142727402568208099333, 668116984367537839863404997363674463013819344360973789225908130, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![11138995338719967117707651429946643610926711888065378727794037029061, 0, 0]]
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
end LeanCAP.Input.M0f83d6fbc65fecd8080e378dffe06ce4e897b0c9fe02ea674ee98746ce34676a
