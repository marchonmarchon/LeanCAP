import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace LeanCAP.Classification
open Set

def regimes (S : ℝ → Set α) (l u : ℝ) : Prop :=
  l < u ∧ ∀ p, (p < l → (S p).encard = 1) ∧
    (p = l → (S p).encard = 2) ∧
    (l < p → p < u → (S p).encard = 3) ∧
    (p = u → (S p).encard = 2) ∧
    (u < p → (S p).encard = 1)

theorem singleCount {s : Set ℝ} (P : Prop) [Decidable P]
    (h : s.Nonempty ↔ P) (hu : s.Subsingleton) :
    s.encard = if P then 1 else 0 := by
  split
  · rename_i hp
    obtain ⟨x,hx⟩ := h.mpr hp
    apply encard_eq_one.mpr
    refine ⟨x, ?_⟩
    ext z
    rw [mem_singleton_iff]
    exact ⟨fun hz => hu hz hx, fun e => e.symm ▸ hx⟩
  · rename_i hp
    exact encard_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (mt h.mp hp))

/-- Count the three disjoint pieces. Only the middle piece owns the endpoints. -/
theorem threePieces {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : Continuous f)
    (left : StrictAntiOn f (Iic 0)) (mid : StrictMonoOn f (Icc 0 c))
    (right : StrictAntiOn f (Ici c))
    (high : ∀ p, ∃ a, a ≤ 0 ∧ p ≤ f a)
    (low : ∀ p, ∃ a, c ≤ a ∧ f a ≤ p) :
    regimes (fun p => {x | f x = p}) (f 0) (f c) := by
  have order := mid (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc
  refine ⟨order, fun p => ?_⟩
  let L := {x | x < 0 ∧ f x = p}
  let M := {x | x ∈ Icc 0 c ∧ f x = p}
  let R := {x | c < x ∧ f x = p}
  have l : L.encard = if f 0 < p then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        exact he ▸ left hx.le le_rfl hx
      · intro h
        obtain ⟨a,ha,hp⟩ := high p
        obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ha hf.continuousOn
          (show p ∈ Icc (f 0) (f a) from ⟨h.le,hp⟩)
        exact ⟨x,lt_of_le_of_ne hx.2 (fun e => h.ne (e ▸ he)),he⟩
    · exact fun _ hx _ hy => left.injOn hx.1.le hy.1.le (hx.2.trans hy.2.symm)
  have m : M.encard = if f 0 ≤ p ∧ p ≤ f c then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        rw [← he]
        exact ⟨mid.monotoneOn (left_mem_Icc.mpr hc.le) hx hx.1,
          mid.monotoneOn hx (right_mem_Icc.mpr hc.le) hx.2⟩
      · exact fun h => intermediate_value_Icc hc.le hf.continuousOn
          (show p ∈ Icc (f 0) (f c) from h)
    · exact fun _ hx _ hy => mid.injOn hx.1 hy.1 (hx.2.trans hy.2.symm)
  have r : R.encard = if p < f c then 1 else 0 := by
    apply singleCount
    · constructor
      · rintro ⟨x,hx,he⟩
        rw [← he]
        exact right le_rfl hx.le hx
      · intro h
        obtain ⟨a,ha,hp⟩ := low p
        obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ha hf.continuousOn
          (show p ∈ Icc (f a) (f c) from ⟨hp,h.le⟩)
        exact ⟨x,lt_of_le_of_ne hx.1 (fun e => h.ne (he.symm.trans (congrArg f e.symm))),he⟩
    · exact fun _ hx _ hy => right.injOn hx.1.le hy.1.le (hx.2.trans hy.2.symm)
  have d : Disjoint L M := disjoint_left.mpr fun _ hl hm => hl.1.not_ge hm.1.1
  have e : Disjoint (L ∪ M) R := by
    apply disjoint_left.mpr
    rintro x (hl|hm) hr
    · exact hl.1.not_ge (hc.trans hr.1).le
    · exact hr.1.not_ge hm.1.2
  have all : {x | f x = p} = L ∪ M ∪ R := by
    ext x
    constructor
    · intro h
      rcases lt_or_ge x 0 with a|a
      · exact Or.inl (Or.inl ⟨a,h⟩)
      rcases le_or_gt x c with b|b
      · exact Or.inl (Or.inr ⟨⟨a,b⟩,h⟩)
      exact Or.inr ⟨b,h⟩
    · rintro ((a|a)|a) <;> exact a.2
  simp only [all, encard_union_eq e, encard_union_eq d, l, m, r]
  refine ⟨fun h => ?_, fun h => ?_, fun a b => ?_, fun h => ?_, fun h => ?_⟩
  · norm_num [h.not_ge,h.asymm,h.trans order]
  · norm_num [h,order,order.le]
  · norm_num [a,b,a.le,b.le]
  · norm_num [h,order,order.le]
  · norm_num [h.not_ge,h.asymm,order.trans h]
end LeanCAP.Classification
