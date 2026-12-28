import LeanCAP.Uniform
namespace LeanCAP.PAL
open Cert Metric Fixed Set
variable {n : ℕ} {G : Sys (n+1)} {A B : Piece n}
noncomputable section

def finish (A : Piece n) : List (Piece n) → ℝ
  | [] => dec A.hi
  | B::l => finish B l

structure Covers (G : Sys (n+1)) (A : Piece n) (l : List (Piece n)) (u : ℝ → Vec (n+1)) : Prop where
  length : dec A.lo < finish A l
  cont : ContinuousOn u (Icc (dec A.lo) (finish A l))
  root : ∀ s ∈ Icc (dec A.lo) (finish A l), sys G (u s) = target n s
  parts : ∀ C ∈ A::l, Tracks G C u ∧ span C ⊆ Icc (dec A.lo) (finish A l)

theorem Covers.inj {l} {u} (h : Covers G A l u) : InjOn u (Icc (dec A.lo) (finish A l)) := by
  intro s hs t ht e
  have a := (h.root s hs).symm.trans ((congrArg (sys G) e).trans (h.root t ht))
  simpa [target,Formula.axis] using congrFun a (Fin.last n)

theorem joinBox (e : link A B = true) (x : Vec (n+1))
    (h : dist x (center A.d) ≤ dec A.d.r/2) : x ∈ inBox B := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at e
  apply mem_closedBall.mpr
  apply (dist_triangle _ (center A.d) _).trans
  have g : dist (center A.d) (center B.d) ≤ dec B.d.r - dec A.d.r/2 := by
    have bd (i : Fin (n+1)) : dist (center A.d i) (center B.d i) ≤ dec B.d.r - dec A.d.r/2 := by
      have a : 2*|(A.d.c i:ℝ)-B.d.c i|+A.d.r ≤ 2*(B.d.r:ℝ) :=
        by exact_mod_cast of_decide_eq_true (all_true e.2 i)
      rw [Real.dist_eq]
      unfold Cert.center dec
      rw [← sub_div,abs_div,abs_of_pos dp,div_right_comm (A.d.r:ℝ),← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) dp.le
    exact (dist_pi_le_iff (dist_nonneg.trans (bd 0))).mpr bd
  linarith

theorem Tracks.copy {u v : ℝ → Vec (n+1)} (h : Tracks G A u) (e : EqOn v u (span A)) :
    Tracks G A v := ⟨h.1.congr e,fun s hs => by rw [e hs]; exact h.2 s hs⟩

theorem stitch {l : List (Piece n)} (h : chain G A l = true) : ∃ u, Covers G A l u := by
  induction l generalizing A with
  | nil =>
    rw [chain] at h
    obtain ⟨u,a⟩ := uniform h
    refine ⟨u,(estimates h).2.1,a.1,fun s hs => (a.2 s hs).1,?_⟩
    simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨a,Subset.rfl⟩
  | cons B l ih =>
    simp only [chain,Bool.and_eq_true] at h
    obtain ⟨u,a⟩ := uniform h.1.1
    obtain ⟨v,b⟩ := ih h.2
    have eq : dec A.hi = dec B.lo := congrArg dec
      (of_decide_eq_true ((iff_of_eq (Bool.and_eq_true _ _)).mp h.1.2).1)
    have ab := (estimates h.1.1).2.1
    have bc := b.length
    have hb : test G B = true := by
      have ht := h.2
      cases l <;> simp only [chain,Bool.and_eq_true] at ht
      · exact ht
      · exact ht.1.1
    have t := a.2 _ (show dec A.hi ∈ span A from ⟨ab.le,le_rfl⟩)
    have bridge : u (dec A.hi) = v (dec A.hi) :=
      (((b.parts B (by simp)).1.2 _ ⟨eq.ge,eq.le.trans (estimates hb).2.1.le⟩).2.2 _ (joinBox h.1.2 _ t.2.1) t.1)
    let w := fun s => if s ≤ dec A.hi then u s else v s
    have first : EqOn w u (span A) := fun _ hs => if_pos hs.2
    have last : EqOn w v (Icc (dec B.lo) (finish B l)) := by
      intro s hs
      rcases (eq.le.trans hs.1).eq_or_lt with e|e
      · subst s
        exact (first ⟨ab.le,le_rfl⟩).trans bridge
      · exact if_neg e.not_ge
    refine ⟨w,?_⟩
    constructor
    · rw [finish]; linarith
    · rw [finish,← Icc_union_Icc_eq_Icc (ab.le.trans eq.le) bc.le]
      have q := a.1.congr first
      unfold span at q
      rw [eq] at q
      exact q.union_of_isClosed (b.cont.congr last) isClosed_Icc isClosed_Icc
    · intro s hs
      rw [finish] at hs
      rcases le_total s (dec A.hi) with e|e
      · rw [first ⟨hs.1,e⟩]
        exact (a.2 _ ⟨hs.1,e⟩).1
      · rw [last ⟨eq.ge.trans e,hs.2⟩]
        exact b.root _ ⟨eq.ge.trans e,hs.2⟩
    · intro C hc
      rw [finish]
      rcases List.mem_cons.mp hc with rfl|mem
      · exact ⟨Tracks.copy a first,Icc_subset_Icc le_rfl (eq.le.trans bc.le)⟩
      · obtain ⟨tr,sub⟩ := b.parts C mem
        exact ⟨Tracks.copy tr (last.mono sub),sub.trans (Icc_subset_Icc (ab.le.trans eq.le) le_rfl)⟩
end
end LeanCAP.PAL
