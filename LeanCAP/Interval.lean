import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
noncomputable section
namespace LeanCAP
structure Interval where
  lo : ℝ
  hi : ℝ

namespace Interval
def Has (a : Interval) (x : ℝ) := a.lo ≤ x ∧ x ≤ a.hi
def point (x : ℝ) : Interval := ⟨x,x⟩
def plus (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def times (a b : Interval) : Interval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def exponential (a : Interval) : Interval := ⟨Real.exp a.lo,Real.exp a.hi⟩

theorem exactPoint (x : ℝ) : (point x).Has x := ⟨le_rfl,le_rfl⟩
variable {a b : Interval} {x y : ℝ}
theorem Has.plus (hx : a.Has x) (hy : b.Has y) : (a.plus b).Has (x+y) :=
  ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Has.exponential (hx : a.Has x) : a.exponential.Has (Real.exp x) :=
  ⟨Real.exp_le_exp.mpr hx.1,Real.exp_le_exp.mpr hx.2⟩

theorem Has.scale (hx : a.Has x) (k : ℝ) :
    min (a.lo*k) (a.hi*k) ≤ x*k ∧ x*k ≤ max (a.lo*k) (a.hi*k) := by
  rcases le_total 0 k with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_right hx.1 h),
           le_max_of_le_right (mul_le_mul_of_nonneg_right hx.2 h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hx.2 h),
           le_max_of_le_left (mul_le_mul_of_nonpos_right hx.1 h)⟩

theorem Has.times (hx : a.Has x) (hy : b.Has y) : (a.times b).Has (x*y) := by
  have aux (k : ℝ) : min (k*b.lo) (k*b.hi) ≤ k*y ∧ k*y ≤ max (k*b.lo) (k*b.hi) := by
    simpa only [mul_comm _ k] using hy.scale k
  exact ⟨(min_le_min (aux a.lo).1 (aux a.hi).1).trans (hx.scale y).1,
    (hx.scale y).2.trans (max_le_max (aux a.lo).2 (aux a.hi).2)⟩
end Interval
end LeanCAP
