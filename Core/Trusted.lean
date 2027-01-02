import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
noncomputable section
namespace Trusted
open Complex

def Quiet (P : ℂ → ℂ) := ∀ z, P z = 0 → z.re ≤ 0
def Stable (P : ℂ → ℂ) := ∀ z, P z = 0 → z.re < 0
def quad (s t : ℝ) (z : ℂ) := z*z + s*z + t

private theorem parts {s t : ℝ} {z : ℂ} (h : quad s t z = 0) :
    z.re*z.re - z.im*z.im + s*z.re + t = 0 ∧ (2*z.re+s)*z.im = 0 := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp [quad] at r i
  exact ⟨r, by linarith⟩

theorem quadratic (s t : ℝ) : Quiet (quad s t) ↔ 0 ≤ s ∧ 0 ≤ t := by
  constructor
  · intro h
    by_cases d : 0 ≤ s^2-4*t
    · let w := Real.sqrt (s^2-4*t)
      have eq : w^2 = s^2-4*t := Real.sq_sqrt d
      have b := h (↑((-s+w)/2)) (by
        apply Complex.ext <;> simp [quad]; nlinarith)
      simp only [ofReal_re] at b
      have hw : 0 ≤ w := Real.sqrt_nonneg _
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ s-w by linarith) (show 0 ≤ s+w by linarith)]
    · let w := Real.sqrt (4*t-s^2)
      have eq : w^2 = 4*t-s^2 := Real.sq_sqrt (by linarith)
      have b := h ⟨-s/2,w/2⟩ (by
        apply Complex.ext <;> simp [quad] <;> nlinarith)
      change -s/2 ≤ 0 at b
      constructor <;> nlinarith [sq_nonneg s]
  · rintro ⟨hs,ht⟩ z hz
    obtain ⟨r,i⟩ := parts hz
    by_contra! hp
    have e := (mul_eq_zero.mp i).resolve_left (by linarith)
    rw [e] at r
    nlinarith [mul_nonneg hs hp.le]

theorem quadraticStrict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Stable (quad s t) := by
  intro z hz
  obtain ⟨r,i⟩ := parts hz
  by_contra! hp
  have e := (mul_eq_zero.mp i).resolve_left (by linarith)
  rw [e] at r
  nlinarith [mul_nonneg hs.le hp]

-- Quadratic lemmas above adapted from LeanDog Beta 8 LeanCAP/Spectral.lean.
end Trusted
end
namespace Trusted
inductive Label where
  | stable | growing | neutral
  deriving DecidableEq, Repr
inductive E where
  | x | y | c (r : ℚ) | add (a b : E) | mul (a b : E)
structure Model where
  p : ℚ
  q : ℚ
  f : E
  g : E

def val (p q : ℚ) : E → ℚ
  | .x => p
  | .y => q
  | .c r => r
  | .add a b => val p q a + val p q b
  | .mul a b => val p q a * val p q b

def slope (p q u v : ℚ) : E → ℚ
  | .x => u
  | .y => v
  | .c _ => 0
  | .add a b => slope p q u v a + slope p q u v b
  | .mul a b => slope p q u v a * val p q b + val p q a * slope p q u v b

noncomputable def realVal (p q : ℝ) : E → ℝ
  | .x => p
  | .y => q
  | .c r => r
  | .add a b => realVal p q a + realVal p q b
  | .mul a b => realVal p q a * realVal p q b

@[simp] theorem val_real (p q : ℚ) (e : E) :
    realVal p q e = (val p q e : ℝ) := by
  induction e <;> simp_all [realVal, val]

theorem derivative (p q u v : ℚ) (e : E) :
    HasDerivAt (fun t : ℝ => realVal (p + t * u) (q + t * v) e)
      (slope p q u v e : ℝ) 0 := by
  induction e with
  | x => simpa [realVal,slope] using (((hasDerivAt_id' (0 : ℝ)).mul_const (u : ℝ)).const_add (p : ℝ))
  | y => simpa [realVal,slope] using (((hasDerivAt_id' (0 : ℝ)).mul_const (v : ℝ)).const_add (q : ℝ))
  | c r => simpa [realVal,slope] using hasDerivAt_const (0 : ℝ) (r : ℝ)
  | add a b ha hb => simpa [realVal,slope] using ha.add hb
  | mul a b ha hb => simpa [realVal,slope] using ha.mul hb

def classify (s t : ℚ) : Label :=
  if s < 0 ∨ t < 0 then .growing else if 0 < s ∧ 0 < t then .stable else .neutral

def judge (m : Model) : Option Label :=
  if val m.p m.q m.f = 0 ∧ val m.p m.q m.g = 0 then
    let a := slope m.p m.q 1 0 m.f
    let b := slope m.p m.q 0 1 m.f
    let c := slope m.p m.q 1 0 m.g
    let d := slope m.p m.q 0 1 m.g
    some (classify (-(a+d)) (a*d-b*c))
  else none

def Means (P : ℂ → ℂ) : Label → Prop
  | .stable => Stable P
  | .growing => ∃ z, P z = 0 ∧ 0 < z.re
  | .neutral => Quiet P ∧ ∃ z, P z = 0 ∧ z.re = 0

theorem class_sound (s t : ℚ) : Means (quad s t) (classify s t) := by
  unfold classify
  split
  · rename_i h
    change ∃ z, quad s t z = 0 ∧ 0 < z.re
    by_contra! hn
    have hq := (quadratic s t).mp hn
    have : 0 ≤ s ∧ 0 ≤ t := by exact_mod_cast hq
    rcases h with h | h <;> linarith
  · rename_i h
    split
    · rename_i ht
      exact quadraticStrict (by exact_mod_cast ht.1) (by exact_mod_cast ht.2)
    · rename_i hn
      have hs : 0 ≤ s := le_of_not_gt (fun n => h (.inl n))
      have ht : 0 ≤ t := le_of_not_gt (fun n => h (.inr n))
      have htr : 0 ≤ (t : ℝ) := by exact_mod_cast ht
      refine ⟨(quadratic s t).mpr ⟨by exact_mod_cast hs,htr⟩, ?_⟩
      by_cases h0 : t = 0
      · exact ⟨0, by simp [quad,h0], rfl⟩
      have e : s = 0 := by
        by_contra ne
        exact hn ⟨lt_of_le_of_ne hs (Ne.symm ne), lt_of_le_of_ne ht (Ne.symm h0)⟩
      refine ⟨⟨0,Real.sqrt t⟩, ?_, rfl⟩
      apply Complex.ext <;> simp [quad,e]
      nlinarith [Real.sq_sqrt htr]

noncomputable def entry (m : Model) (e : E) (u v : ℚ) : ℝ :=
  deriv (fun t : ℝ => realVal (m.p + t * u) (m.q + t * v) e) 0

noncomputable def characteristic (m : Model) (z : ℂ) : ℂ :=
  (z - entry m m.f 1 0) * (z - entry m m.g 0 1) -
    (entry m m.f 0 1 : ℂ) * entry m m.g 1 0

def Correct (m : Model) (l : Label) : Prop :=
  realVal m.p m.q m.f = 0 ∧ realVal m.p m.q m.g = 0 ∧ Means (characteristic m) l

theorem judge_sound (m : Model) (l : Label) (h : judge m = some l) : Correct m l := by
  unfold judge at h
  split at h
  · rename_i he
    simp only [Option.some.injEq] at h
    subst l
    refine ⟨by simp [he.1],by simp [he.2],?_⟩
    have eq : characteristic m = quad
        ((-(slope m.p m.q 1 0 m.f + slope m.p m.q 0 1 m.g) : ℚ) : ℝ)
        ((slope m.p m.q 1 0 m.f * slope m.p m.q 0 1 m.g -
          slope m.p m.q 0 1 m.f * slope m.p m.q 1 0 m.g : ℚ) : ℝ) := by
      funext z
      have hj (e : E) (u v : ℚ) : entry m e u v = (slope m.p m.q u v e : ℝ) :=
        (derivative m.p m.q u v e).deriv
      simp only [characteristic,hj,quad]
      push_cast
      ring
    rw [eq]
    exact class_sound _ _
  · contradiction

def digits : List Char → ℕ → Option ℕ
  | [], v => some v
  | c :: cs, v =>
    if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then digits cs (10*v + (c.toNat - 48)) else none

def natural : List Char → Option ℕ
  | [] => none
  | cs => digits cs 0

def integer : List Char → Option ℤ
  | '-' :: cs => (natural cs).map (fun a => -(a : ℤ))
  | cs => (natural cs).map Int.ofNat

def rational (p q : String) : Option ℚ := do
  let a ← integer p.toList
  let b ← natural q.toList
  if b = 0 then none else some ((a : ℚ) / b)

def row : List String → List E → Option E
  | [], [e] => some e
  | "x" :: ts, st => row ts (.x :: st)
  | "y" :: ts, st => row ts (.y :: st)
  | "c" :: p :: q :: ts, st => do
    let a ← rational p q
    row ts (.c a :: st)
  | "+" :: ts, b :: a :: st => row ts (.add a b :: st)
  | "*" :: ts, b :: a :: st => row ts (.mul a b :: st)
  | _, _ => none

def parse : List String → Option Model
  | a :: b :: c :: d :: ":" :: ts => do
    let p ← rational a b
    let q ← rational c d
    let f ← row (ts.takeWhile (· != ";")) []
    let g ← row ((ts.dropWhile (· != ";")).drop 1) []
    return ⟨p,q,f,g⟩
  | _ => none

def tokens (raw : String) : List String :=
  (raw.toList.splitOn ' ').map String.ofList

def check (raw : String) := (parse (tokens raw)).bind judge

def Certified (raw : String) (l : Label) : Prop :=
  ∃ m, parse (tokens raw) = some m ∧ Correct m l

theorem sound (raw : String) (l : Label) (h : check raw = some l) : Certified raw l := by
  unfold check at h
  cases he : parse (tokens raw) with
  | none => simp [he] at h
  | some m => exact ⟨m,he,judge_sound m l (by simpa [he] using h)⟩

#print axioms derivative
#print axioms class_sound
#print axioms judge_sound
#print axioms sound
end Trusted

namespace Trusted
theorem stable_excludes_growth {P : ℂ → ℂ} (s : Means P .stable) (g : Means P .growing) : False := by
  obtain ⟨z,h,hp⟩ := g
  exact (not_lt_of_ge (s z h).le) hp

theorem stable_excludes_neutral {P : ℂ → ℂ} (s : Means P .stable) (n : Means P .neutral) : False := by
  obtain ⟨_, z,h,hz⟩ := n
  exact (ne_of_lt (s z h)) hz

theorem neutral_excludes_growth {P : ℂ → ℂ} (n : Means P .neutral) (g : Means P .growing) : False := by
  obtain ⟨z,h,hp⟩ := g
  exact (not_lt_of_ge (n.1 z h)) hp

theorem unique_label {raw : String} {a b : Label}
    (ha : Certified raw a) (hb : Certified raw b) : a = b := by
  obtain ⟨m,hm,_,_,pa⟩ := ha
  obtain ⟨n,hn,_,_,pb⟩ := hb
  have he : m = n := Option.some.inj (hm.symm.trans hn)
  subst n
  cases a <;> cases b <;> first
    | rfl
    | exact (stable_excludes_growth pa pb).elim
    | exact (stable_excludes_growth pb pa).elim
    | exact (stable_excludes_neutral pa pb).elim
    | exact (stable_excludes_neutral pb pa).elim
    | exact (neutral_excludes_growth pa pb).elim
    | exact (neutral_excludes_growth pb pa).elim
#print axioms unique_label
end Trusted
