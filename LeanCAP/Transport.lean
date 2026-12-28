import LeanCAP.Shoot
import LeanCAP.Checks
open Set
noncomputable section
namespace LeanCAP.B16
open Fixed
def Covers (b : Node Box) (x : Node ℝ) : Prop :=
  Holds b.u x.u ∧ Holds b.v x.v ∧ Holds b.w x.w ∧ Holds b.z x.z

theorem push {p : Box} {s : State} {t : ℝ} {a b : Node ℝ} (hp : Holds p t)
    (ha : Covers s.prev a) (hb : Covers s.cur b) (ok : safe s.cur.u = true) :
    Covers (advance p s).cur (step t a b) := by
  have e := hb.1.exp ok
  have m := hp.mul e
  obtain ⟨u,v,w,z⟩ := ha
  obtain ⟨U,V,W,Z⟩ := hb
  exact ⟨((U.add U).sub u).sub m,((V.add V).sub v).sub (m.mul V),
    ((W.add W).sub w).sub (m.mul (W.add (V.mul V))),
    ((Z.add Z).sub z).sub (e.add (m.mul Z))⟩

theorem transport {a p : Box} {x y : ℝ} (hx : Holds a x) (hy : Holds p y)
    (n : ℕ) (ok : (scan a p n).ok = true) :
    Covers (scan a p n).prev (shoot x y n) ∧ Covers (scan a p n).cur (shoot x y (n+1)) := by
  induction n with
  | zero =>
    have z : Holds (point 0) 0 := by simpa using pt 0
    have o : Holds (point 1) 1 := by simpa using pt 1
    exact ⟨⟨z,z,z,z⟩,hx,o,z,z⟩
  | succ n ih =>
    change ((scan a p n).ok && safe (scan a p n).cur.u) = true at ok
    obtain ⟨k,h⟩ := Bool.and_eq_true_iff.mp ok
    have c := ih k
    exact ⟨c.2,push hy c.1 c.2 h⟩

theorem tiny_le {b : Box} {m : ℤ} {x : ℝ} (h : Holds b x) (pos : 0 < m)
    (c : tiny b m = true) : |x| ≤ 1/(m:ℝ) := by
  have p : 0 < (m:ℝ) := by exact_mod_cast pos
  have t := of_decide_eq_true c
  have l : -(D:ℝ) ≤ b.l*(m:ℝ) := by exact_mod_cast t.1
  have u : (b.h:ℝ)*m ≤ D := by exact_mod_cast t.2
  change (b.l:ℝ)/D ≤ x ∧ x ≤ (b.h:ℝ)/D at h
  rw [abs_le,← neg_div]
  constructor
  · exact (show -1/(m:ℝ) ≤ (b.l:ℝ)/D by rw [div_le_div_iff₀ p dp]; linarith).trans h.1
  · exact h.2.trans (by rw [div_le_div_iff₀ dp p]; linarith)

theorem limits {b : Box} {l u : ℤ} {x : ℝ} (h : Holds b x)
    (c : bounded b l u = true) : (l:ℝ) ≤ x ∧ x ≤ (u:ℝ) := by
  have t := of_decide_eq_true c
  change (b.l:ℝ)/D ≤ x ∧ x ≤ (b.h:ℝ)/D at h
  exact ⟨le_trans ((le_div_iff₀ dp).mpr (by exact_mod_cast t.1)) h.1,
    h.2.trans ((div_le_iff₀ dp).mpr (by exact_mod_cast t.2))⟩

def A : ℝ := (an:ℝ)/den
def P : ℝ := (pn:ℝ)/den
def δ : ℝ := 1/10^10
def ε : ℝ := 1/10^22
def I := Icc (A-δ) (A+δ)
def J := Icc (P-ε) (P+ε)

theorem centerBound : |R A P| ≤ 1/10^26 ∧ |V A P| ≤ 1/10^15 := by
  have c := centerCert
  simp only [centerOK,Bool.and_eq_true] at c
  have ha : Holds (ratio an den) A := rat _ _ (by norm_num [den])
  have hp : Holds (ratio pn den) P := rat _ _ (by norm_num [den])
  have h := (transport ha hp 16 c.1.1).2
  have r := tiny_le h.1 (by norm_num : (0:ℤ) < 10^26) c.1.2
  have v := tiny_le h.2.1 (by norm_num : (0:ℤ) < 10^15) c.2
  exact ⟨by simpa only [Int.cast_pow,Int.cast_ofNat] using r,
    by simpa only [Int.cast_pow,Int.cast_ofNat] using v⟩

theorem around_ok (n d : ℤ) (x : ℝ)
    (h : x ∈ Icc ((n:ℝ)/den - (d:ℝ)/den) ((n:ℝ)/den + (d:ℝ)/den)) :
    Holds (around n d) x := by
  have dp' : 0 < den := by norm_num [den]
  have lo := (rat (n-d) den dp').1
  have hi := (rat (n+d) den dp').2
  rw [Int.cast_sub,sub_div] at lo
  rw [Int.cast_add,add_div] at hi
  exact ⟨lo.trans h.1,h.2.trans hi⟩

theorem rectangle {a p : ℝ} (ha : a ∈ I) (hp : p ∈ J) :
    (-100 ≤ W a p ∧ W a p ≤ -20) ∧ (-200 ≤ Z a p ∧ Z a p ≤ -100) := by
  have c := wideCert
  simp only [wideOK,Bool.and_eq_true] at c
  have l : Holds (around an (10^22)) a := around_ok _ _ _ (by
    rw [show (↑((10:ℤ)^22):ℝ)/den = δ by norm_num [δ,den]]; exact ha)
  have r : Holds (around pn (10^10)) p := around_ok _ _ _ (by
    rw [show (↑((10:ℤ)^10):ℝ)/den = ε by norm_num [ε,den]]; exact hp)
  have h := (transport l r 16 c.1.1).2
  have w := limits h.2.2.1 c.1.2
  have z := limits h.2.2.2 c.2
  exact ⟨by simpa only [Int.cast_neg,Int.cast_ofNat] using w,
    by simpa only [Int.cast_neg,Int.cast_ofNat] using z⟩
end LeanCAP.B16
