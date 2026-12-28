import LeanCAP.Chain
open Set Metric
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] {F : E → Y} {a b c r : ℝ}
  {p : ℝ → E} {L : E →L[ℝ] ℝ} {I : Set ℝ}

/-- Recenter the incoming chart on the actual outgoing endpoint. -/
theorem Arc.switch (A : Arc F a b) (B : Branch F L p I r)
    (ab : a ≤ b) (bc : b ≤ c) (k : ℝ) (nk : k ≠ 0)
    (span : ∀ t ∈ Icc b c, L (A.path b) + k*(t-b) ∈ I)
    (inside : dist (A.path b) (p (L (A.path b))) ≤ r) :
    ∃ D : Arc F a c, EqOn D.path A.path (Icc a b) ∧
      EqOn D.path (fun t => B.path (L (A.path b) + k*(t-b))) (Icc b c) ∧
      InjOn D.path (Icc b c) := by
  let φ := fun t => L (A.path b) + k*(t-b)
  have hb : φ b = L (A.path b) := by simp [φ]
  have hs : L (A.path b) ∈ I := hb ▸ (show φ b ∈ I from span b ⟨le_rfl,bc⟩)
  have eq : A.path b = B.path (φ b) := by
    rw [hb]
    exact B.unique _ hs _ (mem_closedBall.mpr inside) ⟨A.root b ⟨ab,le_rfl⟩,rfl⟩
  let u := fun t => if t ≤ b then A.path t else B.path (φ t)
  have l : EqOn u A.path (Icc a b) := fun t ht => if_pos ht.2
  have h : EqOn u (B.path ∘ φ) (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t; exact (l ⟨ab,le_rfl⟩).trans eq
    · exact if_neg e.not_ge
  have ct : ContinuousOn (B.path ∘ φ) (Icc b c) :=
    B.cont.comp (by unfold φ; fun_prop) (fun t ht => span t ht)
  refine ⟨⟨u,?_,?_⟩,l,h,?_⟩
  · rw [← Icc_union_Icc_eq_Icc ab bc]
    exact (A.cont.congr l).union_of_isClosed (ct.congr h) isClosed_Icc isClosed_Icc
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]; exact A.root t ⟨ht.1,e⟩
    · rw [h ⟨e,ht.2⟩]; exact (B.root _ (span t ⟨e,ht.2⟩)).1
  · intro t ht s hs' e
    change u t = u s at e
    rw [h ht,h hs'] at e
    have he := B.injective (span t ht) (span s hs') e
    exact sub_left_inj.mp (mul_left_cancel₀ nk (add_left_cancel he))
end LeanCAP
