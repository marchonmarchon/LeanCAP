
namespace LeanCAP.Flow
open Set Metric
open scoped NNReal
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A finite chain of solution arcs with equal adjacent endpoints. -/
inductive Reach (F : Vec n → Vec n) : ℝ → Vec n → Vec n → Prop
| arc (h : ℝ) (hh : 0 < h) (y : ℝ → Vec n)
    (dy : ∀ t ∈ Icc 0 h, HasDerivWithinAt y (F (y t)) (Icc 0 h) t) :
    Reach F h (y 0) (y h)
| link {u v : ℝ} {x y z : Vec n} (a : Reach F u x y) (b : Reach F v y z) :
    Reach F (u+v) x z

theorem clockBound (n : ℕ) (r t h : ℝ) (ht : t ∈ Icc 0 h) :
    Bound (0 : Vec n) r (fun _ => t) h 0 := by
  apply (constantBound _ _ _).relax _ le_rfl
  rw [abs_of_nonneg ht.1]; exact ht.2

theorem track (F : Vec n → Vec n) (p dp : ℝ → Vec n)
    (r e L K h : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (ht : 0 < h) (size : L*h ≤ r-e)
    (diff : ∀ t, HasDerivAt p (dp t) t)
    (ct : ∀ z : Vec n, Continuous (fun t => F (p t + z) - dp t))
    (rows : ∀ t ∈ Icc 0 h, ∀ i, Bound 0 r (fun z => F (p t + z) i - dp t i) L K)
    (x : Vec n) (hx : x ∈ closedBall (p 0) e) :
    ∃ z ∈ closedBall (p h) r, Reach F h x z ∧
      ∃ y : ℝ → Vec n, y 0 = x ∧ y h = z ∧ ∀ t ∈ Icc 0 h,
        y t ∈ closedBall (p t) r ∧ HasDerivWithinAt y (F (y t)) (Icc 0 h) t := by
  let G := fun (t : ℝ) (z : Vec n) => F (p t + z) - dp t
  have hf : IsPicardLindelof G (⟨0,le_rfl,ht.le⟩ : Icc 0 h) 0
      ⟨r,hr⟩ ⟨e,he⟩ ⟨L,hl⟩ ⟨K,hk⟩ := by
    constructor
    · intro t ht'
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx' y hy
      rw [dist_eq_norm,dist_eq_norm]
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg (x-y)))).mpr
      intro i
      exact (Real.norm_eq_abs _).trans_le ((rows t ht' i).lip x hx' y hy)
    · intro z _; exact (ct z).continuousOn
    · intro t ht' x hx'
      apply (pi_norm_le_iff_of_nonneg hl).mpr
      intro i
      exact (Real.norm_eq_abs _).trans_le ((rows t ht' i).val x hx')
    · simpa [max_eq_left ht.le] using size
  have init : x - p 0 ∈ closedBall (0 : Vec n) e := by
    simpa [mem_closedBall_iff_norm] using hx
  obtain ⟨v,hv,dv⟩ := enclosed hf init
  let y := fun t => p t + v t
  have zero : y 0=x := by change p 0 + v 0=x; rw [show v 0 = x-p 0 from hv]; abel
  have d (t : ℝ) (h' : t ∈ Icc 0 h) : HasDerivWithinAt y (F (y t)) (Icc 0 h) t := by
    have a := (diff t).hasDerivWithinAt.add (dv t h').2
    rw [show dp t + G t (v t) = F (y t) by unfold G y; abel] at a
    exact a
  have b (t : ℝ) (h' : t ∈ Icc 0 h) : y t ∈ closedBall (p t) r := by
    simpa [mem_closedBall_iff_norm,y] using (dv t h').1
  refine ⟨y h,b h (right_mem_Icc.mpr ht.le),?_,y,zero,rfl,fun t h' => ⟨b t h',d t h'⟩⟩
  have arc : Reach F h (y 0) (y h) := Reach.arc h ht y d
  rw [zero] at arc; exact arc
end LeanCAP.Flow
