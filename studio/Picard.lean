
namespace LeanCAP.Flow
open Set Metric
open scoped NNReal
variable {n : ℕ} {c : Fin n → ℝ} {r : ℝ}

/-- Supremum and Lipschitz majorants on a common box. -/
structure Bound (c : Fin n → ℝ) (r : ℝ) (f : (Fin n → ℝ) → ℝ) (b k : ℝ) : Prop where
  val : ∀ x ∈ closedBall c r, |f x| ≤ b
  lip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, |f x-f y| ≤ k*‖x-y‖

theorem constantBound (c : Fin n → ℝ) (r v : ℝ) :
    Bound c r (fun _ => v) |v| 0 := by
  constructor <;> intros <;> simp

theorem stateBound (c : Fin n → ℝ) (r : ℝ) (i : Fin n) :
    Bound c r (fun x => x i) (|c i|+r) 1 := by
  have p (x y : Fin n → ℝ) : |x i-y i| ≤ ‖x-y‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
  constructor
  · intro x hx
    calc
      _ ≤ |c i| + |x i-c i| := by simpa using abs_add_le (c i) (x i-c i)
      _ ≤ _ := add_le_add le_rfl ((p x c).trans (mem_closedBall_iff_norm.mp hx))
  · intro x _ y _
    simpa using p x y

variable {f g : (Fin n → ℝ) → ℝ} {a b k l : ℝ}

theorem Bound.plus (u : Bound c r f a k) (v : Bound c r g b l) :
    Bound c r (fun x => f x + g x) (a+b) (k+l) := by
  constructor
  · intro x hx
    exact (abs_add_le _ _).trans (add_le_add (u.val x hx) (v.val x hx))
  · intro x hx y hy
    rw [show f x + g x - (f y + g y) = (f x-f y)+(g x-g y) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (u.lip x hx y hy) (v.lip x hx y hy))

theorem Bound.times (u : Bound c r f a k) (v : Bound c r g b l) :
    Bound c r (fun x => f x * g x) (a*b) (a*l+b*k) := by
  constructor
  · intro x hx
    rw [abs_mul]
    exact mul_le_mul (u.val x hx) (v.val x hx) (abs_nonneg _) ((abs_nonneg _).trans (u.val x hx))
  · intro x hx y hy
    rw [show f x * g x - f y * g y = f x*(g x-g y)+g y*(f x-f y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_assoc]
    exact add_le_add
      (mul_le_mul (u.val x hx) (v.lip x hx y hy) (abs_nonneg _) ((abs_nonneg _).trans (u.val x hx)))
      (mul_le_mul (v.val y hy) (u.lip x hx y hy) (abs_nonneg _) ((abs_nonneg _).trans (v.val y hy)))

theorem Bound.relax (u : Bound c r f a k) (ha : a ≤ b) (hk : k ≤ l) :
    Bound c r f b l :=
  ⟨fun x hx => (u.val x hx).trans ha,
   fun x hx y hy => (u.lip x hx y hy).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

theorem step (F : (Fin n → ℝ) → Fin n → ℝ) (c : Fin n → ℝ) (r L K h : ℝ)
    (hr : 0 ≤ r) (hl : 0 ≤ L) (hk : 0 ≤ K) (ht : 0 ≤ h) (size : L*h ≤ r)
    (rows : ∀ i, Bound c r (fun x => F x i) L K) :
    ∃ y : ℝ → Fin n → ℝ, y 0 = c ∧ ∀ t ∈ Icc 0 h,
      y t ∈ closedBall c r ∧ HasDerivWithinAt y (F (y t)) (Icc 0 h) t := by
  have hf : IsPicardLindelof (fun _ => F) (⟨0,le_rfl,ht⟩ : Icc 0 h) c
      ⟨r,hr⟩ 0 ⟨L,hl⟩ ⟨K,hk⟩ := by
    constructor
    · intro t _
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg (x-y)))).mpr
      intro i
      exact (Real.norm_eq_abs _).trans_le ((rows i).lip x hx y hy)
    · intro x _
      exact continuousOn_const
    · intro t _ x hx
      apply (pi_norm_le_iff_of_nonneg hl).mpr
      intro i
      exact (Real.norm_eq_abs _).trans_le ((rows i).val x hx)
    · simpa [max_eq_left ht] using size
  exact enclosed hf (mem_closedBall_self le_rfl)

end LeanCAP.Flow
