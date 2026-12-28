import LeanCAP.Crossing
open Set Metric
noncomputable section
namespace LeanCAP.Example
def F (z : ℝ × ℝ) := z.2 - z.1^2
def L := ContinuousLinearMap.fst ℝ ℝ ℝ
def P := ContinuousLinearMap.snd ℝ ℝ ℝ
def A := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
def p (s : ℝ) := (s,(0:ℝ))
def I := Icc (-(1/8:ℝ)) (1/8)
theorem update (s : ℝ) (z : ℝ × ℝ) : step F L A s z = (s,z.1^2) := by
  change (z.1-(z.1-s),z.2-(z.2-z.1^2)) = _
  simp
def cert : Tube F L p I (1/8) where
  A := A
  inj := Prod.swap_injective
  pred := (continuous_id.prodMk continuous_const).continuousOn
  radius := by norm_num
  q := ⟨1/2,by norm_num⟩
  small := by change (1/2:ℝ) < 1; norm_num
  residual := by
    intro s hs
    rw [update,Prod.dist_eq,NNReal.coe_mk]
    simp only [p,dist_self,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg s)]
    obtain ⟨h,g⟩ := hs
    apply max_lt <;> nlinarith
  contract := by
    intro s hs
    have bd (x) (hx : x ∈ closedBall (p s) (1/8)) : |x.1| ≤ 1/4 := by
      rw [mem_closedBall,Prod.dist_eq] at hx
      have e : |x.1-s| ≤ 1/8 := by rw [← Real.dist_eq]; exact (max_le_iff.mp hx).1
      obtain ⟨h,g⟩ := hs
      rw [abs_le] at e ⊢
      constructor <;> linarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [update,update,Prod.dist_eq,NNReal.coe_mk]
    simp only [dist_self,Real.dist_eq]
    refine max_le (mul_nonneg (by norm_num) dist_nonneg) ?_
    rw [sq_sub_sq,abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
    · linarith [abs_add_le x.1 y.1,bd x hx,bd y hy]
    · rw [← Real.dist_eq,Prod.dist_eq]
      exact le_max_left _ _

theorem parabola :
    (∀ y < 0, Fiber F L P p (-(1/8)) (1/8) (1/8) y = ∅) ∧
    (∃ u, Fiber F L P p (-(1/8)) (1/8) (1/8) 0 = {u}) ∧
    ∀ y ∈ Ioc (0:ℝ) (1/64), ∃ u v, u ≠ v ∧ Fiber F L P p (-(1/8)) (1/8) (1/8) y = {u,v} := by
  obtain ⟨B⟩ := cert.validate
  have df (x : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 2
  have dd (x : ℝ) : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  obtain ⟨c,_,z,_,H⟩ := quantitativeFold (a := -(1/8)) (b := 1/8) (k := 1)
    (by norm_num) (by norm_num) (fun x _ => df x) (fun x _ => dd x)
    (by intros; norm_num) (by norm_num) (by norm_num)
  have e : c = 0 := by linarith
  subst c
  have rep (s) (hs : s ∈ I) : P (B.path s) = s^2 := by
    obtain ⟨h,t⟩ := B.root s hs
    change (B.path s).2 - (B.path s).1^2 = 0 at h
    change (B.path s).1 = s at t
    rw [t] at h
    exact sub_eq_zero.mp h
  obtain ⟨a,b,d⟩ := B.count P rep H
  norm_num at a b
  norm_num only [zero_pow (by decide : 2 ≠ 0), sub_zero, neg_sq, min_self, one_mul, zero_add] at d
  exact ⟨a,⟨_,b⟩,d⟩
end LeanCAP.Example
