import Trusted
/- Beta 10. Adapted from LeanCAP Spectral under Apache-2.0. -/
namespace Trusted.Exact
open Complex
noncomputable section
def cubic (a b c : ℝ) (z : ℂ) := z*z*z + a*z*z + b*z + c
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
end

def classify3 (a b c : ℚ) : Label :=
  if 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ c ≤ a*b then
    if 0 < c ∧ c < a*b then .stable else .neutral
  else .growing

theorem cubic_sound (a b c : ℚ) : Means (cubic a b c) (classify3 a b c) := by
  unfold classify3
  split
  · rename_i h
    have ht : 0 ≤ (a : ℝ) ∧ 0 ≤ (b : ℝ) ∧ 0 ≤ (c : ℝ) ∧ (c : ℝ) ≤ a*b := by exact_mod_cast h
    split
    · rename_i hs
      have hp : 0 < (c : ℝ) ∧ (c : ℝ) < a*b := by exact_mod_cast hs
      apply cubicStrict _ _ hp.1 hp.2
      · exact lt_of_le_of_ne ht.1 (by intro e; rw [← e] at hp; linarith)
      · exact lt_of_le_of_ne ht.2.1 (by intro e; rw [← e] at hp; linarith)
    · rename_i hn
      refine ⟨(hurwitz _ _ _).mpr ht, ?_⟩
      by_cases hc : c = 0
      · exact ⟨0, by simp [cubic,hc],rfl⟩
      have e : c = a*b := h.2.2.2.eq_or_lt.resolve_right (fun lt =>
        hn ⟨lt_of_le_of_ne h.2.2.1 (Ne.symm hc),lt⟩)
      refine ⟨⟨0,Real.sqrt b⟩, ?_, rfl⟩
      have sq := Real.sq_sqrt ht.2.1
      apply Complex.ext <;> simp [cubic,e] <;> nlinarith [congrArg (fun t : ℝ => t*a) sq,
        congrArg (fun t : ℝ => t*Real.sqrt b) sq]
  · rename_i hn
    change ∃ z, cubic a b c z = 0 ∧ 0 < z.re
    by_contra! h
    exact hn (by exact_mod_cast (hurwitz _ _ _).mp h)

inductive Input where
  | one (a : ℚ)
  | two (a b c d : ℚ)
  | three (a b c d e f g h i : ℚ)

noncomputable def determinant : Input → ℂ → ℂ
  | .one a => fun z => z - a
  | .two a b c d => det2 a b c d
  | .three a b c d e f g h i => det3 a b c d e f g h i

def decideLabel : Input → Label
  | .one a => if a < 0 then .stable else if 0 < a then .growing else .neutral
  | .two a b c d => classify (-(a+d)) (a*d-b*c)
  | .three a b c d e f g h i =>
    classify3 (-(a+e+i)) (a*e+a*i+e*i-b*d-c*g-f*h)
      (a*f*h+b*d*i+c*e*g-a*e*i-b*f*g-c*d*h)

theorem matrix_sound (m : Input) : Means (determinant m) (decideLabel m) := by
  cases m with
  | one a =>
    simp only [decideLabel,determinant]
    split
    · rename_i h
      intro z hz
      rw [sub_eq_zero.mp hz]
      simpa using h
    · rename_i h
      split
      · rename_i hp
        exact ⟨a,sub_self _,by simpa using hp⟩
      · rename_i hn
        have e : a = 0 := by linarith
        subst a
        simp [Means, Quiet]
  | two a b c d =>
    have eq : determinant (.two a b c d) = quad (↑(-(a+d) : ℚ)) (↑(a*d-b*c : ℚ)) := by
      funext z
      simp only [determinant,det2,quad]
      push_cast
      ring
    rw [eq]
    exact class_sound _ _
  | three a b c d e f g h i =>
    have eq : determinant (.three a b c d e f g h i) =
        cubic (↑(-(a+e+i) : ℚ)) (↑(a*e+a*i+e*i-b*d-c*g-f*h : ℚ))
          (↑(a*f*h+b*d*i+c*e*g-a*e*i-b*f*g-c*d*h : ℚ)) := by
      funext z
      simp only [determinant,det3,cubic]
      push_cast
      ring
    rw [eq]
    exact cubic_sound _ _ _

def readMatrix : List String → Option Input
  | ["M",":",a,b] => do return .one (← rational a b)
  | ["M",":",a,b,c,d,";",e,f,g,h] => do
    return .two (← rational a b) (← rational c d) (← rational e f) (← rational g h)
  | ["M",":",a,b,c,d,e,f,";",g,h,i,j,k,l,";",m,n,o,p,q,r] => do
    return .three (← rational a b) (← rational c d) (← rational e f)
      (← rational g h) (← rational i j) (← rational k l)
      (← rational m n) (← rational o p) (← rational q r)
  | _ => none

def checkMatrix (raw : String) := (readMatrix (tokens raw)).map decideLabel

def CertifiedMatrix (raw : String) (l : Label) : Prop :=
  ∃ m, readMatrix (tokens raw) = some m ∧ Means (determinant m) l

theorem sound (raw : String) (l : Label) (h : checkMatrix raw = some l) :
    CertifiedMatrix raw l := by
  unfold checkMatrix at h
  cases e : readMatrix (tokens raw) with
  | none => simp [e] at h
  | some m =>
    have eq : decideLabel m = l := by simpa [e] using h
    exact ⟨m,e,eq ▸ matrix_sound m⟩

theorem unique_label {raw : String} {a b : Label}
    (ha : CertifiedMatrix raw a) (hb : CertifiedMatrix raw b) : a = b := by
  obtain ⟨m,hm,pa⟩ := ha
  obtain ⟨n,hn,pb⟩ := hb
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

#print axioms cubic_sound
#print axioms matrix_sound
#print axioms sound
#print axioms unique_label
end Trusted.Exact
