import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
open Set
namespace Lake
noncomputable section
set_option maxHeartbeats 5000000
def G (a r z : ℝ) := a*(1+z^8)^2-8*r*z^7
def V (z : ℝ) := 7*z-z^9
def Turn (a r j z t : ℝ) :=
  j*(600+t/6)*(1+z^8)-a*z*(1+z^8)+r*z^8=0 ∧ G a r z=0

lemma low (a r : ℝ) (A : a ∈ Icc 1.98575 2.09475) (R : r ∈ Icc 3.7 3.9) :
    StrictAntiOn (G a r) (Icc 0 0.8) := by
  obtain ⟨a1,a2⟩ := A
  obtain ⟨r1,r2⟩ := R
  have ha : 0<a := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold G; fun_prop)
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨xp,xu⟩ := hx
  have h := hasDerivAt_id' x
  have hd := ((((h.fun_pow 8).const_add 1).fun_pow 2).const_mul a).sub
    ((h.fun_pow 7).const_mul (8*r))
  unfold G
  change deriv ((fun y : ℝ => a * (1 + y ^ 8) ^ 2) - fun y => 8 * r * y ^ 7) x < 0
  rw [hd.deriv]
  have b : a*(1+x^8)*x ≤ 2.09475*(1+0.8^8)*0.8 := by gcongr
  have n : 16*a*(1+x^8)*x-56*r < 0 := by linarith
  have k := mul_neg_of_pos_of_neg (pow_pos xp 6) n
  norm_num
  linarith only [k]

lemma rise : StrictMonoOn V (Icc 0 0.8) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold V; fun_prop)
  intro z hz
  rw [interior_Icc] at hz
  obtain ⟨zp,zu⟩ := hz
  have h := hasDerivAt_id' z
  unfold V
  change 0 < deriv ((fun y : ℝ => 7 * y) - fun x => x ^ 9) z
  rw [((h.const_mul 7).sub (h.fun_pow 9)).deriv]
  have k : z^8 ≤ (0.8:ℝ)^8 := by gcongr
  norm_num
  linarith

lemma timeEq {a r j z t : ℝ} (hz : G a r z=0) :
  j*(600+t/6)*(1+z^8)-a*z*(1+z^8)+r*z^8=0 ↔ 8*j*(600+t/6)=a*V z := by
  have p : 0 < 1+z^8 := by positivity
  unfold V
  unfold G at hz
  constructor
  · intro h
    apply mul_right_cancel₀ p.ne'
    linear_combination 8*h + z*hz
  · intro h
    linear_combination (1+z^8)/8*h - z/8*hz

lemma mid {a r z : ℝ} (ha : 0<a) (a2 : a ≤ 2.09475) (r1 : 3.7 ≤ r)
    (zl : 0.8 ≤ z) (zu : z ≤ 1.25) : G a r z < 0 := by
  have zp : 0<z := by linarith
  have m : (1+z^8)^2 ≤ 12*z^7 := by
    have h : 1+2*z*z^7+z^9*z^7 ≤ 12*z^7 := by
      by_cases k : z ≤ 1
      · have u : z^9 ≤ (1:ℝ)^9 := by gcongr
        have v : (0.8:ℝ)^7 ≤ z^7 := by gcongr
        nlinarith only [v,mul_le_mul_of_nonneg_right k (pow_pos zp 7).le,
          mul_le_mul_of_nonneg_right u (pow_pos zp 7).le]
      · have q := (not_le.mp k).le
        have u : z^9 ≤ (1.25:ℝ)^9 := by gcongr
        have v : (1:ℝ)^7 ≤ z^7 := by gcongr
        nlinarith only [v,mul_le_mul_of_nonneg_right zu (pow_pos zp 7).le,
          mul_le_mul_of_nonneg_right u (pow_pos zp 7).le]
    linarith only [h]
  unfold G
  have n : 12*a < 8*r := by linarith
  linarith only [mul_le_mul_of_nonneg_left m ha.le,mul_lt_mul_of_pos_right n (pow_pos zp 7)]

lemma high {z : ℝ} (h : 1.25 ≤ z) : V z ≤ 1.6 := by
  have zp : 0 < z := by linarith
  by_cases k : z ≤ 1.5
  · have v : (1.25:ℝ)^8 ≤ z^8 := by gcongr
    unfold V
    linarith only [k,mul_le_mul_of_nonneg_left v zp.le]
  · have q := (not_le.mp k).le
    have v : (1.5:ℝ)^8 ≤ z^8 := by gcongr
    unfold V
    linarith only [zp,mul_le_mul_of_nonneg_left v zp.le]

theorem uniform {a r j : ℝ}
    (A : a ∈ Icc 1.98575 2.09475) (R : r ∈ Icc 3.7 3.9)
    (J : j ∈ Icc 0.001145 0.001155) :
    ∃ z t : ℝ, 0 < z ∧ 2529.54976 < t ∧ t < 3027.99225 ∧ Turn a r j z t ∧
      ∀ y u : ℝ, 0 ≤ y → 0 ≤ u → Turn a r j y u → y=z ∧ u=t := by
  have mono := low a r A R
  obtain ⟨a1,a2⟩ := A
  obtain ⟨r1,r2⟩ := R
  obtain ⟨j1,j2⟩ := J
  have ha : 0<a := by linarith
  have hr : 0<r := by linarith
  have hj : 0<j := by linarith
  have gl : 0 < G a r 0.68375568981 := by unfold G; linarith only [a1,r2]
  have gu : G a r 0.69551528521 < 0 := by unfold G; linarith only [a2,r1]
  have con : Continuous (G a r) := by unfold G; fun_prop
  obtain ⟨z,hz,hg⟩ := intermediate_value_Icc' (by norm_num : (0.68375568981:ℝ) ≤ 0.69551528521)
    con.continuousOn (show (0:ℝ) ∈ Icc (G a r 0.69551528521) (G a r 0.68375568981) from ⟨gu.le,gl.le⟩)
  obtain ⟨zl,zu⟩ := hz
  have zp : 0 < z := by linarith
  have zz : z ∈ Icc (0:ℝ) 0.8 := ⟨zp.le,by linarith⟩
  have vl := rise.monotoneOn (show (0.68375568981:ℝ) ∈ Icc 0 0.8 by constructor <;> norm_num) zz zl
  have vu := rise.monotoneOn zz (show (0.69551528521:ℝ) ∈ Icc 0 0.8 by constructor <;> norm_num) zu
  have v1 := mul_le_mul_of_nonneg_left vl ha.le
  have v2 := mul_le_mul_of_nonneg_left vu ha.le
  unfold V at v1 v2
  let t := 6*(a*V z/(8*j)-600)
  have ht : 8*j*(600+t/6)=a*V z := by unfold t; field_simp; ring
  have tl : 2529.54976 < t := by
    by_contra! k
    unfold V at ht
    linarith only [v1,ht,a1,j2,mul_le_mul_of_nonneg_left k hj.le]
  have tu : t < 3027.99225 := by
    by_contra! k
    unfold V at ht
    linarith only [v2,ht,a2,j1,mul_le_mul_of_nonneg_left k hj.le]
  refine ⟨z,t,zp,tl,tu,⟨(timeEq hg).mpr ht,hg⟩,?_⟩
  intro y u yp up hy
  have huv := (timeEq hy.2).mp hy.1
  have yu : y ≤ 0.8 := by
    by_contra! k
    by_cases w : y ≤ 1.25
    · exact (mid ha a2 r1 k.le w).ne hy.2
    · have v := high (not_le.mp w).le
      linarith only [huv,mul_le_mul_of_nonneg_left v ha.le,a2,j1,mul_nonneg hj.le up]
  have yz := mono.injOn (show y ∈ Icc (0:ℝ) 0.8 from ⟨yp,yu⟩) zz (hy.2.trans hg.symm)
  subst y
  exact ⟨rfl,mul_left_cancel₀ hj.ne' (by linarith only [ht,huv] : j*u=j*t)⟩

#print axioms uniform

theorem physical {s K c j : ℝ} (S : s ∈ Icc 0.845 0.855) (H : K ∈ Icc 2.35 2.45)
    (C : c ∈ Icc 0.0185 0.0195) (J : j ∈ Icc 0.001145 0.001155) :
    ∃ z t : ℝ, 0 < z ∧ 2529.54976 < t ∧ t < 3027.99225 ∧ Turn (s*K) (200*c) j z t ∧
      ∀ y u : ℝ, 0 ≤ y → 0 ≤ u → Turn (s*K) (200*c) j y u → y=z ∧ u=t := by
  apply uniform _ _ J
  · obtain ⟨sl,su⟩ := S
    obtain ⟨kl,ku⟩ := H
    have sp : 0 < s := by linarith
    have kp : 0 < K := by linarith
    constructor
    · linarith only [mul_le_mul sl kl (by norm_num) sp.le]
    · linarith only [mul_le_mul su ku kp.le (by norm_num)]
  · obtain ⟨cl,cu⟩ := C
    constructor <;> linarith

#print axioms physical
end
end Lake
