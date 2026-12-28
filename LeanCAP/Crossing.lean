import LeanCAP.Fold
import LeanCAP.Tube
open Set Metric
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : E → Y} {L : E →L[ℝ] ℝ} {p : ℝ → E} {a b r : ℝ}

/-- All physical zeros inside the closed section tube, at a given parameter. -/
def Fiber (F : E → Y) (L P : E →L[ℝ] ℝ) (p : ℝ → E) (a b r y : ℝ) :=
  {x | F x = 0 ∧ L x ∈ Icc a b ∧ dist x (p (L x)) ≤ r ∧ P x = y}

omit [NormedSpace ℝ Y] in
theorem Branch.count (B : Branch F L p (Icc a b) r) (P : E →L[ℝ] ℝ)
    {f : ℝ → ℝ} (rep : ∀ s ∈ Icc a b, P (B.path s) = f s)
    {c h : ℝ} (H : Fold f a b c h) :
    (∀ y < f c, Fiber F L P p a b r y = ∅) ∧
    Fiber F L P p a b r (f c) = {B.path c} ∧
    ∀ y ∈ Ioc (f c) (f c+h), ∃ u v : E, u ≠ v ∧ Fiber F L P p a b r y = {u,v} := by
  have classify (x : E) (y : ℝ) :
      x ∈ Fiber F L P p a b r y ↔ ∃ s ∈ Icc a b, f s = y ∧ x = B.path s := by
    constructor
    · rintro ⟨z,hs,hx,e⟩
      have eq := B.unique _ hs x (mem_closedBall.mpr hx) ⟨z,rfl⟩
      exact ⟨_,hs,(rep _ hs).symm.trans ((congrArg P eq.symm).trans e),eq⟩
    · rintro ⟨s,hs,e,rfl⟩
      obtain ⟨z,eq⟩ := B.root s hs
      exact ⟨z,eq.symm ▸ hs,by rw [eq]; exact (B.inside s hs).le,(rep s hs).trans e⟩
  have hc := Ioo_subset_Icc_self H.inside
  refine ⟨?_,?_,?_⟩
  · intro y hy
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨s,hs,e,_⟩ := (classify x y).mp hx
    exact hy.not_ge ((H.lower s hs).trans_eq e)
  · ext x
    rw [classify,mem_singleton_iff]
    constructor
    · rintro ⟨s,hs,e,rfl⟩
      rw [H.one s hs e]
    · exact fun e => ⟨c,hc,rfl,e⟩
  · intro y hy
    obtain ⟨l,hl,t,ht,all⟩ := H.two y hy
    have u : l ∈ Icc a b := ⟨hl.1,hl.2.le.trans hc.2⟩
    have v : t ∈ Icc a b := ⟨hc.1.trans ht.1.le,ht.2⟩
    refine ⟨_,_,fun e => (hl.2.trans ht.1).ne (B.injective u v e),?_⟩
    ext x
    rw [classify,mem_insert_iff,mem_singleton_iff]
    constructor
    · rintro ⟨s,hs,e,rfl⟩
      exact ((all s hs).mp e).imp (congrArg B.path) (congrArg B.path)
    · rintro (e|e)
      · exact ⟨l,u,(all l u).mpr (.inl rfl),e⟩
      · exact ⟨t,v,(all t v).mpr (.inr rfl),e⟩
end LeanCAP
