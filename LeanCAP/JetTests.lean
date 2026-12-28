import LeanCAP.Jet
import LeanCAP.Bratu
import Mathlib.Data.Fin.VecNotation
open Real Set
noncomputable section
namespace LeanCAP
open Formula
namespace Bratu

def row : Formula 3 := add (mul (lit 9) (add (mul (lit 2) (var 0)) (mul (lit (-1)) (var 1))))
    (mul (mul (lit (-1)) (var 2)) (exponential (var 0)))

theorem row_eq : row.eval = fun z => 9*(2*z 0-z 1)-z 2*exp (z 0) := by
  funext z
  simp [row,eval]; ring

theorem row_bounds {x : Space 3} {B : Fin 3 → Interval} (h : ∀ i, (B i).Has (x i))
    (i j : Fin 3) :
    let R : Space 3 → ℝ := fun z => 9*(2*z 0-z 1)-z 2*exp (z 0)
    ((row.diff (axis i)).enclose B).Has (fderiv ℝ R x (axis i)) ∧
    (((row.diff (axis j)).diff (axis i)).enclose B).Has
      (fderiv ℝ (fderiv ℝ R) x (axis i) (axis j)) := by
  have a := (row.jet h (axis i) (axis j)).2
  rw [row_eq] at a
  exact a

theorem critical_row (x : Space 3) (base : x 0 = 1) (p : x 2 = peak) :
    fderiv ℝ row.eval x (axis 0) = 9 ∧
    fderiv ℝ row.eval x (axis 1) = -9 ∧
    fderiv ℝ (fderiv ℝ row.eval) x (axis 0) (axis 0) = -9 := by
  have a : peak * exp 1 = 9 := by
    unfold peak
    rw [mul_assoc,← Real.exp_add]; norm_num
  rw [← Formula.deriv,← Formula.deriv,← Formula.second]
  simp [row,diff,eval,axis,base,p,a]; linarith
end Bratu

namespace Formula
def test : Formula 2 := mul (mul (var 0) (var 0)) (var 1)
def box : Fin 2 → Interval := ![⟨-2,1⟩,⟨1,3⟩]
theorem mixed {x : Space 2} (h : ∀ i, (box i).Has (x i)) :
    fderiv ℝ test.eval x (axis 0) ∈ Icc (-12:ℝ) 6 ∧
    fderiv ℝ (fderiv ℝ test.eval) x (axis 0) (axis 1) ∈ Icc (-4:ℝ) 2 := by
  have b := (test.jet h (axis 0) (axis 1)).2
  norm_num [test,diff,enclose,box,axis,Interval.times,Interval.plus,Interval.Has,
    Interval.point,min_def,max_def] at b
  exact b
end Formula
end LeanCAP
