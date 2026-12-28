import LeanCAP.Adaptive
import LeanCAP.Backtrack
open Set Metric
noncomputable section
namespace LeanCAP.Run
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] {F : E → Y}

def Accepted (trial cap h : ℝ) :=
  ∃ n : ℕ, h = trial*(1/2:ℝ)^n ∧ 0 < h ∧ h < cap ∧
    ∀ i < n, cap ≤ trial*(1/2:ℝ)^i

theorem select {trial cap : ℝ} (ht : 0 < trial) (hc : 0 < cap) :
    ∃ h, Accepted trial cap h := by
  obtain ⟨n,fit,prev⟩ := Implicit.halve ht (by norm_num : (0:ℝ) < 1) hc
  simp only [sub_zero,one_mul] at fit prev
  exact ⟨_,n,rfl,by positivity,fit,prev⟩

/-- The proposed chart can depend on the index, time and actual current root. -/
structure Plan (F : E → Y) (z : E) where
  L : E →L[ℝ] ℝ
  p : ℝ → E
  I : Set ℝ
  r : ℝ
  B : Branch F L p I r
  k : ℝ
  nk : k ≠ 0
  trial : ℝ
  cap : ℝ
  ht : 0 < trial
  hc : 0 < cap
  near : dist z (p (L z)) ≤ r
  span : ∀ h ∈ Ico 0 cap, L z + k*h ∈ I

variable {z : E}
def Plan.atStep (P : Plan F z) (h : ℝ) := P.B.path (P.L z + P.k*h)

def Segment (F : E → Y) (u : ℝ → E) (a b : ℝ) :=
  ∃ P : Plan F (u a), Accepted P.trial P.cap (b-a) ∧
    (∀ t ∈ Icc a b, u t = P.atStep (t-a)) ∧ InjOn u (Icc a b)

/-- Given a local policy preserving an invariant, any finite number of successful
adaptive steps composes into one continuous solution arc. -/
theorem continueN (F : E → Y) (ok : ℕ → ℝ → E → Prop)
    (a : ℝ) (x : E) (root : F x = 0) (start : ok 0 a x) (N : ℕ)
    (policy : ∀ i < N, ∀ t z, F z = 0 → ok i t z →
      ∃ P : Plan F z, ∀ h, Accepted P.trial P.cap h → ok (i+1) (t+h) (P.atStep h)) :
    ∃ (time : ℕ → ℝ) (D : Arc F a (time N)), time 0 = a ∧ D.path a = x ∧
      ok N (time N) (D.path (time N)) ∧ a ≤ time N ∧
      ∀ i < N, a ≤ time i ∧ time i < time (i+1) ∧ time (i+1) ≤ time N ∧
        ok i (time i) (D.path (time i)) ∧ Segment F D.path (time i) (time (i+1)) := by
  induction N with
  | zero =>
    exact ⟨fun _ => a,⟨fun _ => x,continuousOn_const,fun _ _ => root⟩,
      rfl,rfl,start,le_rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨t,A,ta,ax,good,ab,past⟩ := ih (fun i hi => policy i (Nat.lt_succ_of_lt hi))
    obtain ⟨P,next⟩ := policy n (Nat.lt_succ_self n) (t n) _ (A.root _ ⟨ab,le_rfl⟩) good
    obtain ⟨h,fit⟩ := select P.ht P.hc
    have copy := fit
    obtain ⟨_,_,hp,hc,_⟩ := copy
    obtain ⟨D,left,right,inj⟩ := A.switch P.B ab (le_add_of_nonneg_right hp.le) P.k P.nk
      (fun s hs => P.span _ ⟨sub_nonneg.mpr hs.1,by linarith [hs.2]⟩) P.near
    let u := fun i => if i ≤ n then t i else t n+h
    have last : u (n+1) = t n+h := if_neg (by omega)
    have prefix' (i) (hi : i ≤ n) : u i = t i := if_pos hi
    refine ⟨u,?_⟩
    rw [last]
    refine ⟨D,(prefix' 0 (Nat.zero_le _)).trans ta,(left ⟨le_rfl,ab⟩).trans ax,?_,
      ab.trans (le_add_of_nonneg_right hp.le),?_⟩
    · rw [right ⟨le_add_of_nonneg_right hp.le,le_rfl⟩]
      simp only [add_sub_cancel_left]
      exact next h fit
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i
      rw [prefix' n le_rfl,last]
      refine ⟨ab,by linarith,le_rfl,by rw [left ⟨ab,le_rfl⟩]; exact good,?_⟩
      have same := left (show t n ∈ Icc a (t n) from ⟨ab,le_rfl⟩)
      unfold Segment
      rw [show D.path (t n) = A.path (t n) from same]
      exact ⟨P,by rw [add_sub_cancel_left]; exact fit,fun s hs => right hs,inj⟩
    · rw [prefix' i e.le,prefix' (i+1) e]
      obtain ⟨lo,inc,up,earlier,P',accept,rep,unique⟩ := past i e
      refine ⟨lo,inc,by linarith,by rw [left ⟨lo,inc.le.trans up⟩]; exact earlier,?_⟩
      have sub := Icc_subset_Icc lo up
      unfold Segment
      rw [left (show t i ∈ Icc a (t n) from ⟨lo,inc.le.trans up⟩)]
      refine ⟨P',accept,fun s hs => (left (sub hs)).trans (rep s hs),?_⟩
      intro s hs v hv eq
      exact unique hs hv ((left (sub hs)).symm.trans (eq.trans (left (sub hv))))
end LeanCAP.Run
