import LeanCAP.Chain
import LeanCAP.Example
open Set Metric
noncomputable section
namespace LeanCAP.Cubic
open LeanCAP.Example (A L)
def f (s : ℝ) := s-s^3
def F (z : ℝ × ℝ) := z.2 - f z.1 / 4
def P : (ℝ × ℝ) →L[ℝ] ℝ := (4:ℝ) • Example.P
def p (s : ℝ) := (s,f s / 4 + 1/128)

theorem update (s : ℝ) (z : ℝ × ℝ) : step F L A s z = (s,f z.1 / 4) := by
  change (z.1-(z.1-s),z.2-(z.2-f z.1 / 4)) = _
  simp

def cert {I : Set ℝ} (sub : I ⊆ Icc (-1) 1) : Tube F L p I (1/16) where
  A := A
  inj := Prod.swap_injective
  pred := by unfold p f; fun_prop
  radius := by norm_num
  q := ⟨3/4,by norm_num⟩
  small := by change (3/4:ℝ) < 1; norm_num
  residual := by
    intro s _
    rw [update,Prod.dist_eq,NNReal.coe_mk]
    simp only [p,dist_self,Real.dist_eq]
    apply max_lt
    · norm_num
    · rw [abs_lt]; constructor <;> linarith
  contract := by
    intro s hs
    have bd (x) (hx : x ∈ closedBall (p s) (1/16)) : x.1^2 ≤ (17/16:ℝ)^2 := by
      rw [mem_closedBall,Prod.dist_eq] at hx
      have e : |x.1-s| ≤ 1/16 := by rw [← Real.dist_eq]; exact (max_le_iff.mp hx).1
      obtain ⟨h,g⟩ := sub hs
      rw [abs_le] at e
      nlinarith
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [update,update,Prod.dist_eq,NNReal.coe_mk]
    simp only [dist_self,Real.dist_eq]
    refine max_le (mul_nonneg (by norm_num) dist_nonneg) ?_
    rw [show f x.1 / 4 - f y.1 / 4 =
      ((1-x.1^2-x.1*y.1-y.1^2)/4)*(x.1-y.1) by unfold f; ring,abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by norm_num)
    · rw [abs_le]
      constructor <;> nlinarith [bd x hx,bd y hy,sq_nonneg (x.1-y.1),sq_nonneg (x.1+y.1)]
    · rw [← Real.dist_eq,Prod.dist_eq]
      exact le_max_left _ _

theorem identify {I : Set ℝ} (B : Branch F L p I (1/16)) (s) (hs : s ∈ I) :
    P (B.path s) = f s := by
  obtain ⟨h,t⟩ := B.root s hs
  change (B.path s).2 - f (B.path s).1 / 4 = 0 at h
  change (B.path s).1 = s at t
  change 4 * (B.path s).2 = _
  rw [t] at h
  linarith

def d (x : ℝ) := 1-3*x^2
theorem df (x : ℝ) : HasDerivAt f (d x) x := by
  simpa [f,d,Pi.pow_def,Pi.sub_def] using (hasDerivAt_id' x).sub ((hasDerivAt_id' x).pow 3)
theorem dd (x : ℝ) : HasDerivAt d (-6*x) x := by
  convert (((hasDerivAt_id' x).pow 2).const_mul 3).const_sub (1:ℝ) using 1
  simp
  ring

theorem throughBoth :
    ∃ (B : Branch F L p (Icc (-1) 1) (1/16)) (l r h k : ℝ),
      (∀ s ∈ Icc (-1:ℝ) 1, P (B.path s) = f s) ∧
      Fold f (-1) (-1/3) l h ∧ Fold (fun x => -f x) (1/3) 1 r k ∧
      (∀ s : ℝ, deriv f s = 0 ↔ s = l ∨ s = r) ∧
      3*l^2 = 1 ∧ 3*r^2 = 1 ∧ f l = 2*l/3 ∧ f r = 2*r/3 := by
  obtain ⟨A₁⟩ := (cert (I := Icc (-1) (-1/3)) (Icc_subset_Icc le_rfl (by norm_num))).validate
  obtain ⟨A₂⟩ := (cert (I := Icc (-1/3) (1/3)) (Icc_subset_Icc (by norm_num) (by norm_num))).validate
  obtain ⟨A₃⟩ := (cert (I := Icc (1/3) 1) (Icc_subset_Icc (by norm_num) le_rfl)).validate
  obtain ⟨A₁₂,_,_⟩ := A₁.glue A₂ (by norm_num) (by norm_num)
  obtain ⟨B,_,_⟩ := A₁₂.glue A₃ (by norm_num) (by norm_num)
  obtain ⟨l,hl,zl,_,fl⟩ := quantitativeFold (a := -1) (b := -1/3) (k := 1)
    (by norm_num) (by norm_num) (fun x _ => df x) (fun x _ => dd x)
    (by intro x hx; linarith [hx.2]) (by norm_num [d]) (by norm_num [d])
  obtain ⟨r,hr,zr,_,fr⟩ := quantitativeFold (a := 1/3) (b := 1) (k := 1)
    (f := fun x => -f x) (d := fun x => -d x) (dd := fun x => -(-6*x))
    (by norm_num) (by norm_num) (fun x _ => (df x).neg) (fun x _ => (dd x).neg)
    (by intro x hx; linarith [hx.1]) (by norm_num [d]) (by norm_num [d])
  unfold d at zl zr
  have opp : l = -r := by
    nlinarith [hl.2,hr.1]
  refine ⟨B,l,r,_,_,identify B,fl,fr,?_,by linarith,by linarith,?_,?_⟩
  · intro s
    rw [(df s).deriv,d]
    constructor
    · intro z
      rw [opp,← sub_eq_zero (a := s) (b := -r),← sub_eq_zero (a := s) (b := r),← mul_eq_zero]
      nlinarith
    · rintro (rfl|rfl) <;> linarith
  · unfold f; linarith [congrArg (fun t : ℝ => t*l) zl]
  · unfold f; linarith [congrArg (fun t : ℝ => t*r) zr]
end LeanCAP.Cubic
