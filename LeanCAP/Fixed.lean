import LeanCAP.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace LeanCAP.Fixed
def D : ℤ := 2^256
def K : ℤ := 2^128
structure Box where
  l : ℤ
  h : ℤ
  deriving Repr, DecidableEq

def point (i : ℤ) : Box := ⟨i*D,i*D⟩
def ratio (a b : ℤ) : Box := ⟨a*D/b,a*D/b+1⟩
def add (a b : Box) : Box := ⟨a.l+b.l,a.h+b.h⟩
def neg (a : Box) : Box := ⟨-a.h,-a.l⟩
def sub (a b : Box) := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)) / D,
   max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h)) / D + 1⟩
def squareN : ℕ → Box → Box
  | 0, b => b
  | n+1, b => let a := squareN n b; mul a a
def small (a : Box) : Box := ⟨D+a.l/K,D+(a.h/K+1)+8⟩
def exp (a : Box) := squareN 128 (small a)
def safe (a : Box) : Bool := -2*D ≤ a.l && a.h ≤ 2*D

noncomputable section
open Real
def val (a : Box) : Interval := ⟨(a.l:ℝ)/D,(a.h:ℝ)/D⟩
def Holds (a : Box) (x : ℝ) := (val a).Has x
theorem dp : 0 < (D:ℝ) := by norm_num [D]
theorem kp : 0 < (K:ℝ) := by norm_num [K]
theorem rounded (a b : ℤ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ↑(a/b+1) := by
  have p : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ p,div_le_iff₀ p]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le⟩

theorem rat (a b : ℤ) (hb : 0 < b) : Holds (ratio a b) ((a:ℝ)/b) := by
  have h := rounded (a*D) b hb
  unfold Holds val ratio Interval.Has
  dsimp
  rw [div_le_iff₀ dp,le_div_iff₀ dp]
  rw [Int.cast_mul,mul_div_right_comm] at h
  exact h

theorem pt (a : ℤ) : Holds (point a) (a:ℝ) := by
  simp [Holds,val,point,Interval.Has,dp.ne']

variable {a b : Box} {x y : ℝ}
theorem Holds.add (hx : Holds a x) (hy : Holds b y) : Holds (add a b) (x+y) := by
  simpa [Holds,val,Fixed.add,Interval.plus,add_div] using Interval.Has.plus hx hy
theorem Holds.sub (hx : Holds a x) (hy : Holds b y) : Holds (sub a b) (x-y) := by
  have t : Holds (neg b) (-y) := by
    simp [Holds,val,neg,Interval.Has,neg_div] at hy ⊢
    exact ⟨hy.2,hy.1⟩
  exact hx.add t

theorem Holds.mul (hx : Holds a x) (hy : Holds b y) : Holds (mul a b) (x*y) := by
  have h := Interval.Has.times hx hy
  let u := min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h))
  let v := max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h))
  have r : (u:ℝ)/(D*D:ℝ) ≤ x*y ∧ x*y ≤ (v:ℝ)/(D*D:ℝ) := by
    simpa only [u,v,Int.cast_min,Int.cast_max,Int.cast_mul,min_div_div_right dp.le,
      max_div_div_right dp.le,Interval.Has,Interval.times,val,div_mul_div_comm,
      min_div_div_right (mul_pos dp dp).le,max_div_div_right (mul_pos dp dp).le] using h
  rw [← div_div,← div_div] at r
  have pd : 0 < D := by norm_num [D]
  exact ⟨(div_le_div_of_nonneg_right (rounded u D pd).1 dp.le).trans r.1,
    r.2.trans (div_le_div_of_nonneg_right (rounded v D pd).2 dp.le)⟩

theorem squaring (n : ℕ) (h : Holds a (Real.exp x)) :
    Holds (squareN n a) (Real.exp ((2:ℝ)^n*x)) := by
  induction n with
  | zero => simpa [squareN] using h
  | succ n ih =>
    rw [show (2:ℝ)^(n+1)*x = 2^n*x+2^n*x by ring,Real.exp_add]
    exact ih.mul ih

theorem Holds.exp (h : Holds a x) (ok : safe a = true) : Holds (Fixed.exp a) (Real.exp x) := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at ok
  change (a.l:ℝ)/D ≤ x ∧ x ≤ (a.h:ℝ)/D at h
  have xl : -2 ≤ x := le_trans ((le_div_iff₀ dp).mpr (by exact_mod_cast ok.1)) h.1
  have xu : x ≤ 2 := h.2.trans ((div_le_iff₀ dp).mpr (by exact_mod_cast ok.2))
  let t := x/(K:ℝ)
  have tl : ↑(a.l/K)/(D:ℝ) ≤ t := by
    refine (div_le_div_of_nonneg_right (rounded a.l K (by norm_num [K])).1 dp.le).trans ?_
    rw [div_right_comm]; exact div_le_div_of_nonneg_right h.1 kp.le
  have tu : t ≤ ↑(a.h/K+1)/(D:ℝ) := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (rounded a.h K (by norm_num [K])).2 dp.le)
    rw [div_right_comm]; exact div_le_div_of_nonneg_right h.2 kp.le
  have t2 : t ≤ 1/2 := by
    apply (div_le_iff₀ kp).mpr
    exact xu.trans (by norm_num [K])
  have err : 2*t^2 ≤ 8/(D:ℝ) := by
    have sq : x^2 ≤ 4 := by nlinarith
    have dk : (D:ℝ) = (K:ℝ)^2 := by norm_num [D,K]
    rw [dk,show t = _ from (rfl : t = x/(K:ℝ)),div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have est : Real.exp t ≤ 1+t+2*t^2 := by
    have one := Real.add_one_le_exp (-t)
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at one
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-t)
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  have hs : Holds (small a) (Real.exp t) := by
    simp only [Holds,val,Interval.Has,small,Int.cast_add,add_div,div_self dp.ne',
      Int.cast_ofNat,Int.cast_one] at tu ⊢
    constructor <;> linarith [Real.add_one_le_exp t]
  have e : (2:ℝ)^128*t = x := by
    have eq : (2:ℝ)^128 = (K:ℝ) := by norm_num [K]
    rw [eq]; exact mul_div_cancel₀ _ kp.ne'
  simpa only [e] using squaring 128 hs

end
end LeanCAP.Fixed
