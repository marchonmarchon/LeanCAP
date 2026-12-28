import LeanCAP.BratuBounds
open Set Real
noncomputable section
namespace LeanCAP.Bratu

/-- A uniform lower support for p exp x, including where the affine term is negative. -/
theorem support {p t m : ℝ} (hp : 0 < p) (hm : 0 ≤ m) (ht : m ≤ p*exp t) (x : ℝ) :
    m*(x-t+1) ≤ p*exp x := by
  rcases le_total (x-t+1) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hm h).trans (mul_pos hp (exp_pos x)).le
  calc
    _ ≤ p*exp t * exp (x-t) := mul_le_mul ht (Real.add_one_le_exp _) h (mul_pos hp (exp_pos _)).le
    _ = p*exp x := by rw [mul_assoc,← Real.exp_add]; ring_nf

/-- Outside [1/2,3/2] one node alone produces too much excess to cancel
the maximum possible deficit at the other node. -/
theorem trap {p x y : ℝ} (hp : peak-1/16 ≤ p)
    (balance : p*exp x + p*exp y = 9*(x+y)) : x ∈ I := by
  have pos : 0 < p := by linarith [peakBound.1]
  have pq : peak * exp 1 = 9 := by
    unfold peak; rw [mul_assoc,← Real.exp_add]; norm_num
  have b : 141/16 ≤ p*exp 1 := by
    linarith [mul_le_mul_of_nonneg_right hp (Real.exp_pos 1).le, Real.exp_one_lt_three]
  have atShift (t k : ℝ) (hk : k ≤ exp t) :
      141/16*k ≤ p*exp (1+t) := by
    rw [Real.exp_add,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 141/16)).trans
      (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
  have mid : 9 ≤ p*exp (1+1/32) := by
    linarith [atShift (1/32) _ (Real.add_one_le_exp _)]
  have other := support pos (by norm_num) mid y
  have sq : exp (1/2)^2 = exp 1 := by rw [sq,← Real.exp_add]; norm_num
  have l : 4/7 ≤ exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    nlinarith [Real.exp_one_lt_three]
  have u : 8/5 ≤ exp (1/2) := by
    nlinarith [Real.exp_one_gt_d9,Real.exp_pos (1/2)]
  have lo : 5 ≤ p*exp (1+ -(1/2)) := by linarith [atShift _ _ l]
  have hi : 14 ≤ p*exp (1+1/2) := by linarith [atShift _ _ u]
  constructor
  · linarith [support pos (by norm_num) lo x]
  · linarith [support pos (by norm_num) hi x]

theorem allRoots {p : ℝ} (hp : peak-1/16 ≤ p) :
    {z | Sol p z} = roots p := by
  ext z
  constructor
  · intro s
    obtain ⟨h,k⟩ := (show Sol p z from s)
    exact ⟨trap (y := z.2) hp (by linarith),trap (y := z.1) hp (by linarith),h,k⟩
  · exact fun s => s.2.2

/-- No state-space restriction in any of the three conclusions. -/
theorem globalFold :
    (∀ p > peak, {z | Sol p z} = ∅) ∧ {z | Sol peak z} = {((1,1) : ℝ × ℝ)} ∧
    ∀ p ∈ Ico (peak-1/16) peak, ∃ a ∈ Ico (1/2:ℝ) 1, ∃ b ∈ Ioc (1:ℝ) (3/2),
      {z | Sol p z} = {(a,a),(b,b)} := by
  refine ⟨fun p h => (allRoots (p := p) (by linarith)).trans (fold.1 p h),
    (allRoots (by linarith : peak-1/16 ≤ peak)).trans fold.2.1,?_⟩
  intro p hp
  rw [allRoots hp.1]
  exact fold.2.2 _ hp
end LeanCAP.Bratu
