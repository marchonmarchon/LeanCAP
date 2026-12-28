import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set
namespace LeanCAP

/-- Exact level counts, with a certified two-root height. -/
structure Fold (f : ℝ → ℝ) (a b c h : ℝ) : Prop where
  inside : c ∈ Ioo a b
  height : 0 < h
  lower : ∀ x ∈ Icc a b, f c ≤ f x
  one : ∀ x ∈ Icc a b, f x = f c → x = c
  two : ∀ y ∈ Ioc (f c) (f c + h), ∃ l ∈ Ico a c, ∃ r ∈ Ioc c b,
    ∀ x ∈ Icc a b, f x = y ↔ x = l ∨ x = r

theorem quantitativeFold {f d dd : ℝ → ℝ} {a b k : ℝ}
    (hk : 0 < k) (ab : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (ddf : ∀ x ∈ Icc a b, HasDerivAt d (dd x) x)
    (curv : ∀ x ∈ Icc a b, 2*k ≤ dd x)
    (left : d a < 0) (right : 0 < d b) :
    ∃ c ∈ Ioo a b, d c = 0 ∧
      (∀ x ∈ Icc a b, f c + k*(x-c)^2 ≤ f x) ∧
      Fold f a b c (k * min ((a-c)^2) ((b-c)^2)) := by
  have cd : ContinuousOn d (Icc a b) := fun x hx => (ddf x hx).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc a b) := fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨c,hc,z⟩ := intermediate_value_Icc ab.le cd (show (0:ℝ) ∈ Icc (d a) (d b) from ⟨left.le,right.le⟩)
  have ac : a < c := lt_of_le_of_ne hc.1 (by intro e; rw [e,z] at left; exact lt_irrefl _ left)
  have cb : c < b := lt_of_le_of_ne hc.2 (by intro e; rw [← e,z] at right; exact lt_irrefl _ right)
  have slope (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x < y) :
      2*k*(y-x) ≤ d y - d x := by
    have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope d dd xy (cd.mono sub)
      (fun t ht => ddf t (sub (Ioo_subset_Icc_self ht)))
    exact (le_div_iff₀ (sub_pos.mpr xy)).mp ((curv u (sub (Ioo_subset_Icc_self hu))).trans_eq e)
  let g := fun x => f x - k*(x-c)^2
  let v := fun x => d x - k*(2*(x-c))
  have dg (x) (hx : x ∈ Icc a b) : HasDerivAt g (v x) x := by
    have p := (df x hx).sub (((hasDerivAt_id' x).sub_const c).pow 2 |>.const_mul k)
    simpa [g,v,Pi.sub_def,Pi.pow_def] using p
  have cg : ContinuousOn g (Icc a b) := fun x hx => (dg x hx).continuousAt.continuousWithinAt
  have compare (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (xy : x < y) :
      (y ≤ c → g y ≤ g x) ∧ (c ≤ x → g x ≤ g y) := by
    have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope g v xy (cg.mono sub)
      (fun t ht => dg t (sub (Ioo_subset_Icc_self ht)))
    have q := sub (Ioo_subset_Icc_self hu)
    have eq := (eq_div_iff (sub_pos.mpr xy).ne').mp e
    unfold v at eq
    constructor
    · intro h
      have t := slope u c q hc (hu.2.trans_le h)
      have s : d u - k*(2*(u-c)) ≤ 0 := by linarith
      linarith [mul_nonpos_of_nonpos_of_nonneg s (sub_pos.mpr xy).le]
    · intro h
      have t := slope c u hc q (h.trans_lt hu.1)
      have s : 0 ≤ d u - k*(2*(u-c)) := by linarith
      linarith [mul_nonneg s (sub_pos.mpr xy).le]
  have bound (x) (hx : x ∈ Icc a b) : f c + k*(x-c)^2 ≤ f x := by
    have e : g c ≤ g x := by
      rcases lt_trichotomy x c with h|h|h
      · exact (compare x c hx hc h).1 le_rfl
      · rw [h]
      · exact (compare c x hc hx h).2 le_rfl
    simp [g] at e
    linarith
  have sl : StrictAntiOn f (Icc a c) := by
    intro x hx y hy h
    have t := (compare x y ⟨hx.1,hx.2.trans hc.2⟩ ⟨hy.1,hy.2.trans hc.2⟩ h).1 hy.2
    have lt : (y-c)^2 < (x-c)^2 := by nlinarith [hy.2]
    unfold g at t
    linarith [mul_lt_mul_of_pos_left lt hk]
  have sr : StrictMonoOn f (Icc c b) := by
    intro x hx y hy h
    have t := (compare x y ⟨hc.1.trans hx.1,hx.2⟩ ⟨hc.1.trans hy.1,hy.2⟩ h).2 hx.1
    have lt : (x-c)^2 < (y-c)^2 := by nlinarith [hx.1]
    unfold g at t
    linarith [mul_lt_mul_of_pos_left lt hk]
  refine ⟨c,⟨ac,cb⟩,z,bound,⟨⟨ac,cb⟩,mul_pos hk (lt_min (sq_pos_of_ne_zero (sub_ne_zero.mpr ac.ne))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr cb.ne'))),?_,?_,?_⟩⟩
  · intro x hx
    linarith [bound x hx,mul_nonneg hk.le (sq_nonneg (x-c))]
  · intro x hx eq
    by_contra ne
    linarith [bound x hx,mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  · intro y hy
    have ya : y ≤ f a := hy.2.trans ((add_le_add_right (mul_le_mul_of_nonneg_left
      (min_le_left _ _) hk.le) _).trans (bound a (left_mem_Icc.mpr ab.le)))
    have yb : y ≤ f b := hy.2.trans ((add_le_add_right (mul_le_mul_of_nonneg_left
      (min_le_right _ _) hk.le) _).trans (bound b (right_mem_Icc.mpr ab.le)))
    obtain ⟨l,hl,el⟩ := intermediate_value_Icc' ac.le (cf.mono (Icc_subset_Icc le_rfl cb.le))
      (show y ∈ Icc (f c) (f a) from ⟨hy.1.le,ya⟩)
    obtain ⟨r,hr,er⟩ := intermediate_value_Icc cb.le (cf.mono (Icc_subset_Icc ac.le le_rfl))
      (show y ∈ Icc (f c) (f b) from ⟨hy.1.le,yb⟩)
    refine ⟨l,⟨hl.1,lt_of_le_of_ne hl.2 (fun e => hy.1.ne (e ▸ el : f c = y))⟩,
      r,⟨lt_of_le_of_ne hr.1 (fun e => hy.1.ne (e.symm ▸ er : f c = y)),hr.2⟩,?_⟩
    intro x hx
    constructor
    · intro e
      rcases le_total x c with t|t
      · exact Or.inl (sl.injOn ⟨hx.1,t⟩ hl (e.trans el.symm))
      · exact Or.inr (sr.injOn ⟨t,hx.2⟩ hr (e.trans er.symm))
    · rintro (rfl|rfl) <;> assumption
end LeanCAP
