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
namespace LeanCAP.Spectral
open Complex

def Quiet (P : ℂ → ℂ) := ∀ z, P z = 0 → z.re ≤ 0
def Stable (P : ℂ → ℂ) := ∀ z, P z = 0 → z.re < 0
def quad (s t : ℝ) (z : ℂ) := z*z + s*z + t
def cubic (a b c : ℝ) (z : ℂ) := z*z*z + a*z*z + b*z + c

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

private theorem crossing (a b c : ℝ) (hc : 0 ≤ c) :
    ∃ r : ℝ, 0 ≤ r ∧ r*r*r-a*r*r+b*r-c = 0 := by
  let u := |a|+|b|+|c|+1
  have h : 1 ≤ u := by unfold u; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have p : 0 ≤ u := by linarith
  have j : |b|+|c| ≤ u-a := by unfold u; linarith [le_abs_self a]
  have l : 0 ≤ u*u*u-a*u*u+b*u-c := by
    have i := mul_le_mul_of_nonneg_right j (mul_nonneg p p)
    have k : u ≤ u*u := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left k (abs_nonneg b),
      mul_le_mul_of_nonneg_left (show 1 ≤ u*u by linarith) (abs_nonneg c),
      mul_le_mul_of_nonneg_right (neg_le_abs b) p, le_abs_self c]
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc p
    (f := fun x => x*x*x-a*x*x+b*x-c) (by fun_prop)
    (show (0:ℝ) ∈ Set.Icc (0*0*0-a*0*0+b*0-c) _ from ⟨by linarith,l⟩)
  exact ⟨r,hr.1,er⟩

theorem hurwitz (a b c : ℝ) : Quiet (cubic a b c) ↔
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ c ≤ a*b := by
  by_cases neg : c < 0
  · obtain ⟨r,hr,er⟩ := crossing (-a) b (-c) (by linarith)
    have pos : 0 < r := hr.lt_of_ne (by rintro e; rw [← e] at er; linarith)
    have root : cubic a b c ↑r = 0 := by
      apply Complex.ext <;> simp [cubic]; linarith
    exact ⟨fun H => False.elim (pos.not_ge (H _ root)), fun H => False.elim (neg.not_ge H.2.2.1)⟩
  have hc := le_of_not_gt neg
  obtain ⟨r,hr,er⟩ := crossing a b c hc
  let s := a-r
  let t := b-r*s
  have eq : c = r*t := by unfold t s; linarith
  have ea : a = s+r := by unfold s; ring
  have eb : b = t+r*s := by unfold t; ring
  have ed : a*b-c = s*(t+r*a) := by rw [eq,eb,ea]; ring
  have factor (z : ℂ) : cubic a b c z = (z+r)*quad s t z := by
    unfold cubic quad
    rw [eq,eb,ea]
    push_cast
    ring
  constructor
  · intro H
    have hq : Quiet (quad s t) := by
      intro z hz
      exact H z (by rw [factor,hz,mul_zero])
    obtain ⟨hs,ht⟩ := (quadratic s t).mp hq
    have ha : 0 ≤ a := by linarith
    exact ⟨ha, by rw [eb]; positivity, hc, sub_nonneg.mp (by rw [ed]; positivity)⟩
  · rintro ⟨ha,hb,_,hd⟩ z hz
    rw [factor] at hz
    rcases mul_eq_zero.mp hz with e|e
    · rw [eq_neg_of_add_eq_zero_left e]; simp [hr]
    · have ht : 0 ≤ t := by nlinarith [mul_nonneg hr ha]
      have hs : 0 ≤ s := by
        by_contra! hn
        have h : t+r*a ≤ 0 := by
          by_contra! hp
          linarith [mul_neg_of_neg_of_pos hn hp]
        nlinarith [mul_nonneg hr ha]
      exact (quadratic s t).mpr ⟨hs,ht⟩ z e

def Growing (P : ℂ → ℂ) := ∃ z, P z = 0 ∧ 0 < z.re

theorem growth {P : ℂ → ℂ} (h : ¬ Quiet P) : Growing P := by
  unfold Quiet at h
  push Not at h
  exact h

theorem cubicStrict {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : c < a*b) : Stable (cubic a b c) := by
  intro z hz
  have le := (hurwitz a b c).mpr ⟨ha.le,hb.le,hc.le,hd.le⟩ z hz
  refine le.lt_of_ne ?_
  intro zero
  have r := congrArg Complex.re hz
  have i := congrArg Complex.im hz
  simp [cubic,zero] at r i
  have f : (b-z.im*z.im)*z.im = 0 := by linarith
  rcases mul_eq_zero.mp f with e|e
  · rw [show b = z.im*z.im by linarith] at hd
    linarith
  · rw [e] at r
    linarith

/-- Characteristic determinant of a real 2 by 2 matrix in row order. -/
def det2 (a b c d : ℝ) (z : ℂ) := (z-a)*(z-d)-b*c

/-- Cofactor expansion of det(z I - M), with real entries in row order. -/
def det3 (a b c d e f g h i : ℝ) (z : ℂ) :=
  (z-a)*((z-e)*(z-i)-f*h) - b*(d*(z-i)+f*g) - c*(d*h+(z-e)*g)

theorem shift (P : ℂ → ℂ) (r : ℝ) :
    Quiet (fun z => P (z+r)) ↔ ∀ w, P w = 0 → w.re ≤ r := by
  constructor
  · intro h w hw
    have t := h (w-r) (by simpa using hw)
    simpa [sub_nonpos] using t
  · intro h z hz
    have t := h (z+r) hz
    simpa using t

end LeanCAP.Spectral
