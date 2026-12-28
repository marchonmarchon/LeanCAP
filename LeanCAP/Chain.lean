import LeanCAP.Crossing
open Set Metric
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] {F : E → Y} {a b c r : ℝ}
  {p : ℝ → E} {L : E →L[ℝ] ℝ}

structure Arc (F : E → Y) (a b : ℝ) where
  path : ℝ → E
  cont : ContinuousOn path (Icc a b)
  root : ∀ t ∈ Icc a b, F (path t) = 0

def Branch.arc (B : Branch F L p (Icc a b) r) : Arc F a b :=
  ⟨B.path,B.cont,fun t ht => (B.root t ht).1⟩

theorem Arc.attach (A : Arc F a b) (B : Branch F L p (Icc b c) r)
    (ab : a ≤ b) (bc : b ≤ c) (phase : L (A.path b) = b)
    (near : dist (A.path b) (p b) ≤ r) :
    ∃ D : Arc F a c, EqOn D.path A.path (Icc a b) ∧ EqOn D.path B.path (Icc b c) := by
  have eq := B.unique b ⟨le_rfl,bc⟩ _ (mem_closedBall.mpr near) ⟨A.root b ⟨ab,le_rfl⟩,phase⟩
  let u := fun t => if t ≤ b then A.path t else B.path t
  have l : EqOn u A.path (Icc a b) := fun t ht => if_pos ht.2
  have h : EqOn u B.path (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      exact (l ⟨ab,le_rfl⟩).trans eq
    · exact if_neg e.not_ge
  refine ⟨⟨u,?_,?_⟩,l,h⟩
  · rw [← Icc_union_Icc_eq_Icc ab bc]
    exact (A.cont.congr l).union_of_isClosed (B.cont.congr h) isClosed_Icc isClosed_Icc
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]
      exact A.root t ⟨ht.1,e⟩
    · rw [h ⟨e,ht.2⟩]
      exact (B.root t ⟨e,ht.2⟩).1

theorem Branch.glue (A : Branch F L p (Icc a b) r) (B : Branch F L p (Icc b c) r)
    (ab : a ≤ b) (bc : b ≤ c) :
    ∃ D : Branch F L p (Icc a c) r, EqOn D.path A.path (Icc a b) ∧
      EqOn D.path B.path (Icc b c) := by
  obtain ⟨D,l,h⟩ := A.arc.attach B ab bc (A.root b ⟨ab,le_rfl⟩).2 (A.inside b ⟨ab,le_rfl⟩).le
  change EqOn D.path A.path (Icc a b) at l
  refine ⟨⟨D.path,D.cont,?_,?_,?_⟩,l,h⟩
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]; exact A.inside _ ⟨ht.1,e⟩
    · rw [h ⟨e,ht.2⟩]; exact B.inside _ ⟨e,ht.2⟩
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]; exact A.root _ ⟨ht.1,e⟩
    · rw [h ⟨e,ht.2⟩]; exact B.root _ ⟨e,ht.2⟩
  · intro t ht
    rcases le_total t b with e|e
    · rw [l ⟨ht.1,e⟩]; exact A.unique _ ⟨ht.1,e⟩
    · rw [h ⟨e,ht.2⟩]; exact B.unique _ ⟨e,ht.2⟩
end LeanCAP
