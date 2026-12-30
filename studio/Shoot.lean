import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic

noncomputable section
namespace LeanDog
open Set Metric
open scoped NNReal
set_option maxHeartbeats 2000000

def drive (a b q t x : ℝ) := q*t*(1-t)-a*x-b*x^2

def Sol (F : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt y (F t (y t)) (Icc 0 1) t

theorem enclosure {F : ℝ → ℝ → ℝ} {l u dl du y : ℝ → ℝ}
    (sol : Sol F y) (lo : l 0 ≤ y 0) (hi : y 0 ≤ u 0)
    (ld : ∀ t, HasDerivAt l (dl t) t) (ud : ∀ t, HasDerivAt u (du t) t)
    (lower : ∀ t ∈ Icc (0:ℝ) 1, dl t < F t (l t))
    (upper : ∀ t ∈ Icc (0:ℝ) 1, F t (u t) < du t) :
    ∀ t ∈ Icc (0:ℝ) 1, y t ∈ Icc (l t) (u t) := by
  have ct : ContinuousOn y (Icc (0:ℝ) 1) := fun t h => (sol t h).continuousWithinAt
  have dy (t : ℝ) (h : t ∈ Ico (0:ℝ) 1) : HasDerivWithinAt y (F t (y t)) (Ici t) t :=
    (sol t (Ico_subset_Icc_self h)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem h)
  intro t ht
  constructor
  · apply image_le_of_deriv_right_lt_deriv_boundary'
      (fun x _ => (ld x).continuousAt.continuousWithinAt)
      (fun x _ => (ld x).hasDerivWithinAt) lo ct dy _ ht
    intro x hx eq
    rw [← eq]
    exact lower x (Ico_subset_Icc_self hx)
  · apply image_le_of_deriv_right_lt_deriv_boundary ct dy hi ud _ ht
    intro x hx eq
    rw [eq]
    exact upper x (Ico_subset_Icc_self hx)

theorem dissipate {a b q k : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (gap : k+2*b ≤ a)
    {y z : ℝ → ℝ} (dy : Sol (drive a b q) y) (dz : Sol (drive a b q) z)
    (byy : ∀ t ∈ Icc (0:ℝ) 1, -1 ≤ y t) (bzz : ∀ t ∈ Icc (0:ℝ) 1, -1 ≤ z t) :
    ∀ t ∈ Icc (0:ℝ) 1, (1+k*t)*(y t-z t)^2 ≤ (y 0-z 0)^2 := by
  let V := fun t : ℝ => (1+k*t)*(y t-z t)^2
  let D := fun t : ℝ => (k-2*(1+k*t)*(a+b*(y t+z t)))*(y t-z t)^2
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt V (D t) (Icc 0 1) t := by
    unfold D V
    convert (((hasDerivAt_id' t).const_mul k).const_add 1).hasDerivWithinAt.mul
      (((dy t ht).sub (dz t ht)).pow 2) using 1 <;> simp [drive] <;> ring
  have m : AntitoneOn V (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := D)
      (fun t ht => (d t ht).continuousWithinAt) (fun t ht => (d t (interior_subset ht)).mono interior_subset)
    intro t ht
    have h := interior_subset ht
    have s : k ≤ a+b*(y t+z t) := by
      nlinarith [mul_le_mul_of_nonneg_left (byy t h) hb,mul_le_mul_of_nonneg_left (bzz t h) hb]
    unfold D
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have e := mul_nonneg (mul_nonneg hk.le h.1) (hk.le.trans s)
    linarith
  intro t ht
  simpa [V] using m (left_mem_Icc.mpr zero_le_one) ht ht.1

theorem closedShot (F : ℝ → ℝ → ℝ) (l u dl du : ℝ → ℝ)
    (pic : IsPicardLindelof F (⟨0,le_rfl,zero_le_one⟩ : Icc (0:ℝ) 1) 0 1 (1/2) (1/2) 1)
    (start : l 0 < u 0) (inside : Icc (l 0) (u 0) ⊆ closedBall (0:ℝ) ((1/2:ℝ≥0):ℝ))
    (ld : ∀ t, HasDerivAt l (dl t) t) (ud : ∀ t, HasDerivAt u (du t) t)
    (lower : ∀ t ∈ Icc (0:ℝ) 1, dl t < F t (l t))
    (upper : ∀ t ∈ Icc (0:ℝ) 1, F t (u t) < du t)
    (lp : l 0 < l 1) (up : u 1 < u 0) :
    ∃ y, Sol F y ∧ y 1=y 0 ∧ y 0 ∈ Ioo (l 0) (u 0) ∧
        ∀ t ∈ Icc (0:ℝ) 1, y t ∈ Icc (l t) (u t) := by
  obtain ⟨A,da,ca⟩ := pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let R := fun x => x-A (x,1)
  have cr : ContinuousOn R (Icc (l 0) (u 0)) := by
    unfold R
    refine continuousOn_id.sub ?_
    exact ca.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨inside hx,right_mem_Icc.mpr zero_le_one⟩)
  have sol (x) (hx : x ∈ Icc (l 0) (u 0)) : Sol F (fun t => A (x,t)) :=
    (da x (inside hx)).2
  have bounds (x) (hx : x ∈ Icc (l 0) (u 0)) :
      ∀ t ∈ Icc (0:ℝ) 1, A (x,t) ∈ Icc (l t) (u t) := by
    have e : A (x,0)=x := (da x (inside hx)).1
    exact enclosure (sol x hx) (by simpa only [e] using hx.1)
      (by simpa only [e] using hx.2) ld ud lower upper
  have rl : R (l 0) < 0 := sub_neg.mpr (lp.trans_le
    (bounds _ (left_mem_Icc.mpr start.le) 1 (right_mem_Icc.mpr zero_le_one)).1)
  have ru : 0 < R (u 0) := sub_pos.mpr (lt_of_le_of_lt
    (bounds _ (right_mem_Icc.mpr start.le) 1 (right_mem_Icc.mpr zero_le_one)).2 up)
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc start.le cr
    (show (0:ℝ) ∈ Icc (R (l 0)) (R (u 0)) from ⟨rl.le,ru.le⟩)
  have init : A (x,0)=x := (da x (inside hx)).1
  refine ⟨fun t => A (x,t),sol x hx,?_,?_,bounds x hx⟩
  · exact (sub_eq_zero.mp e).symm.trans init.symm
  · dsimp only; rw [init]
    exact ⟨lt_of_le_of_ne hx.1 (by intro h; rw [h,e] at rl; exact lt_irrefl _ rl),
      lt_of_le_of_ne hx.2 (by intro h; rw [← h,e] at ru; exact lt_irrefl _ ru)⟩

end LeanDog
