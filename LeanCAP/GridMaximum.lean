import LeanCAP.B32Fold
namespace LeanCAP.Scale.GridMaximum
open Cert Sparse Real Metric
noncomputable section
variable {n : ℕ}
def prev (x : Vec (n+1)) (i : Fin (n+1)) := if h : i.val > 0 then x ⟨i.val-1,by omega⟩ else 0
def next (x : Vec (n+1)) (i : Fin (n+1)) := if h : i.val < n then x ⟨i.val+1,by omega⟩ else 0
def lap (x : Vec (n+1)) (i : Fin (n+1)) := ((n+2:ℝ)^2)*(2*x i-(prev x i + next x i))
def state (x : Vec (n+1+1)) : Vec (n+1) := fun i => x i.castSucc
def sol (x : Vec (n+1+1)) := ∀ i, lap (state x) i = x (Fin.last (n+1)) * exp (state x i)

theorem cross (x y : Vec (n+1)) : ∑ i, x i * prev y i = ∑ i, y i * next x i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => y i * next x i)]
  simp only [show prev y 0 = 0 by simp [prev], show next x (Fin.last n) = 0 by simp [next],
    mul_zero,zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [prev,next,i.isLt]
  exact mul_comm _ _

theorem green (x y : Vec (n+1)) : ∑ i, x i * lap y i = ∑ i, y i * lap x i := by
  simp only [lap,mul_sub,mul_add,← mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have a (u v : Vec (n+1)) : ∑ i, u i*((n+2:ℝ)^2)*prev v i = ∑ i, v i*((n+2:ℝ)^2)*next u i := by
    have H := congrArg (fun t : ℝ => ((n+2:ℝ)^2)*t) (cross u v)
    dsimp only at H
    rw [Finset.mul_sum, Finset.mul_sum] at H
    simpa only [← mul_assoc, mul_comm ((n+2:ℝ)^2) (u _), mul_comm ((n+2:ℝ)^2) (v _)] using H
  rw [a x y,a y x,add_comm (∑ i, y i*((n+2:ℝ)^2)*next x i)]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem top {x : Vec (n+1+1)} {v : Vec (n+1)} (p : 0 < x (Fin.last (n+1))) (sx : sol x)
    (pos : ∀ i, 0 < v i) (null : ∀ i, lap v i = x (Fin.last (n+1)) * exp (state x i) * v i)
    (y : Vec (n+1+1)) (sy : sol y) (ge : x (Fin.last (n+1)) ≤ y (Fin.last (n+1))) : y = x := by
  let gap := fun i => v i * (y (Fin.last (n+1)) * exp (state y i) -
    x (Fin.last (n+1)) * exp (state x i) * (state y i - state x i + 1))
  have total : ∑ i, gap i = 0 := by
    have eq (i) : gap i = (v i * lap (state y) i - state y i * lap v i) -
        (v i * lap (state x) i - state x i * lap v i) := by
      unfold gap
      rw [sx i,sy i,null i]
      ring
    simp only [eq,Finset.sum_sub_distrib,green v (state y),green v (state x),sub_self]
  have a (i : Fin (n+1)) : x (Fin.last (n+1)) * exp (state x i) * exp (state y i - state x i) = x (Fin.last (n+1)) * exp (state y i) := by
    rw [mul_assoc,← Real.exp_add,add_sub_cancel]
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ gap i := by
    apply mul_nonneg (pos i).le
    apply sub_nonneg.mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right ge (exp_pos (state y i)).le)
    rw [← a i]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_pos p (exp_pos _)).le
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp total
  have st (i) : state y i = state x i := by
    by_contra bad
    have t := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr bad))
      (mul_pos p (exp_pos (state x i)))
    rw [a i] at t
    exact (mul_pos (pos i) (sub_pos.mpr (t.trans_le (mul_le_mul_of_nonneg_right ge
      (exp_pos (state y i)).le)))).ne' (z i (Finset.mem_univ i))
  have pr : y (Fin.last (n+1)) = x (Fin.last (n+1)) := by
    have b := (mul_eq_zero.mp (z 0 (Finset.mem_univ 0))).resolve_left (pos 0).ne'
    rw [st,sub_self,zero_add,mul_one] at b
    exact mul_right_cancel₀ (exp_pos _).ne' (sub_eq_zero.mp b)
  funext i
  exact Fin.lastCases (motive := fun j => y j = x j) pr st i


theorem equations (z : Vec (size (n+1))) (h : sys (augment (bratu (n+1)) 0) z = 0) :
    sol (base (n+1) z) ∧ ∀ i, lap (fun j => z (right j)) i =
      (base (n+1) z) (Fin.last (n+1)) * exp (state (base (n+1) z) i) * z (right i) := by
  have m := matches_auto (bratu (n+1)) 0
  constructor
  · intro i
    have a := (m.primal z i).symm.trans (congrFun h (left i))
    simp only [bratu,diffusive,lap,state,prev,next] at *
    split_ifs at * <;> simp [Code.real,Formula.eval] at * <;>
      first | omega | linarith
  · intro i
    have a := (m.dual z i).symm.trans (congrFun h (right i))
    simp only [bratu,diffusive,lap,state,prev,next] at *
    split_ifs at * <;> simp only [Code.real,Formula.eval,Formula.diff,vell,velp,basel,basep,Pi.zero_apply] at a <;> simp at * <;>
      first | omega | linarith

theorem maximum32 :
    ∃ x : Vec 33, sol x ∧ 3.51215155227051274976275 < x 32 ∧
      x 32 < 3.51215155227051274976276 ∧ ∀ y, sol y → y ≠ x → y 32 < x 32 := by
  obtain ⟨z,⟨_,hz,lo,hi,pos,_⟩,_⟩ := B32.fold
  obtain ⟨sx,hv⟩ := equations (n := 31) z hz
  refine ⟨base 32 z,sx,lo,hi,?_⟩
  intro y sy ne
  by_contra! ge
  exact ne (top (n := 31) (x := base 32 z) (pos 64) sx (v := fun j => z (right j)) (fun i => pos _) hv y sy ge)
end
end LeanCAP.Scale.GridMaximum
