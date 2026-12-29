import LeanCAP.Engine
-- Coordinates: x, p. Pivot: x.
namespace LeanCAP.Input.Ma2fdfffb2c73bab7bde1a6c5404ad5b72c1c0bdef840b27d58ff56e46360729d
open LeanCAP LeanCAP.Sparse LeanCAP.Sparse.Code LeanCAP.Cert Metric Function
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def model : Model 1 := ![(plus (times (const (32)) (times (times (var 0) (var 0)) (times (exponential (var 0)) (exponential (var 0))))) (times (const (-1)) (times (var 1) (times (plus (const (1)) (times (exponential (var 0)) (exponential (var 0)))) (plus (const (1)) (times (exponential (var 0)) (exponential (var 0))))))))]
noncomputable def original (x : Vec 2) : Vec 1 :=
  ![((((32 : ℝ) / 1)*(((x 0)*(x 0))*((Real.exp (x 0))*(Real.exp (x 0)))))+(((-1 : ℝ) / 1)*((x 1)*((((1 : ℝ) / 1)+((Real.exp (x 0))*(Real.exp (x 0))))*(((1 : ℝ) / 1)+((Real.exp (x 0))*(Real.exp (x 0))))))))]
def scale : Fin 1 → ℕ := ![1]

theorem translation (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = (scale i : ℝ) * original x i := by
  fin_cases i <;> norm_num [model, original, scale, real, Formula.eval] <;> ring

theorem sameZeros (x : Vec 2) (i : Fin 1) :
    (model i).real.eval x = 0 ↔ original x i = 0 := by
  have hp : (scale i : ℝ) ≠ 0 := by fin_cases i <;> norm_num [scale]
  rw [translation, mul_eq_zero, or_iff_right hp]

def witness : Data 3 where
  c := ![138913296168825669672043792206418149143676208934892362995163074573833207041052, 115792089237316195423570985008687907853269984665640564039457584007913129639936, 406873800193763606153818950270296145098128439400028680755789514725692641460486]
  B := ![![418471362264291547373257843880631770238104576315555238479461486240668556947, -114114658768792794131907600046673058402558833577986539594310236128465456395, 0], ![0, 0, 115792089237316195423570985008687907853269984665640564039457584007913129639936], ![-801959186968539133808075406731342060535241200315948646288789305971568464233, 0, 0]]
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
end LeanCAP.Input.Ma2fdfffb2c73bab7bde1a6c5404ad5b72c1c0bdef840b27d58ff56e46360729d
