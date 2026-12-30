import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
noncomputable section
namespace LeanCAP.Enclose
variable {n : ℕ}
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def Eigen (A : Mat n) (z : ℂ) :=
  ∃ v : Fin n → ℂ, (∃ i, v i ≠ 0) ∧ ∀ i, ∑ j, (A i j : ℂ)*v j = z*v i

def InBox (A M R : Mat n) := ∀ i j, |A i j - M i j| ≤ R i j

def radius (M R : Mat n) (i : Fin n) :=
  ∑ j, ((if j.val = i.val then 0 else |M i j|) + R i j)

theorem disc {A M R : Mat n} {z : ℂ} (box : InBox A M R) (ev : Eigen A z) :
    ∃ i, ‖z - (M i i : ℂ)‖ ≤ radius M R i := by
  obtain ⟨v,⟨k,hk⟩,hv⟩ := ev
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨k,Finset.mem_univ _⟩
  have pos := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (Finset.mem_univ _))
  refine ⟨i, le_of_mul_le_mul_right ?_ pos⟩
  have id : (z - (M i i : ℂ))*v i =
      ∑ j, ((A i j : ℂ) - (if j = i then (M i i : ℂ) else 0))*v j := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,hv]
    simp [ite_mul]
  rw [← norm_mul,id]
  unfold radius
  simp only [← Fin.ext_iff]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _) |>.trans
    (mul_le_mul_of_nonneg_left (hi j hj) (by
      have h := (abs_nonneg _).trans (box i j)
      split <;> positivity))
  by_cases h : j = i
  · subst j
    simpa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using box i i
  · simp only [h, if_false, sub_zero, Complex.norm_real,Real.norm_eq_abs]
    linarith [box i j, le_abs_self (A i j-M i j),neg_le_abs (A i j-M i j),
      le_abs_self (M i j),neg_le_abs (M i j), abs_le.mpr
        (show -( |M i j| + R i j) ≤ A i j ∧ A i j ≤ |M i j| + R i j from
          ⟨by linarith [neg_le_abs (M i j),neg_le_abs (A i j-M i j),box i j],
           by linarith [le_abs_self (M i j),le_abs_self (A i j-M i j),box i j]⟩)]

def Enclosed (M R : Mat n) (lo hi : ℝ) :=
  ∀ A, InBox A M R → ∀ z, Eigen A z →
    (∃ i, ‖z - (M i i : ℂ)‖ ≤ radius M R i) ∧ lo ≤ z.re ∧ z.re ≤ hi

theorem enclose (M R : Mat n) (lo hi : ℝ)
    (h : ∀ i, lo ≤ M i i - radius M R i ∧ M i i + radius M R i ≤ hi) :
    Enclosed M R lo hi := by
  intro A hb z hz
  obtain ⟨i,hd⟩ := disc hb hz
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans hd)
  simp only [Complex.sub_re,Complex.ofReal_re] at he
  exact ⟨⟨i,hd⟩,by linarith [(h i).1], by linarith [(h i).2]⟩

/-- Polynomial eigenvector witness. A sign bracket alone would be
insufficient without a nonzero vector and a checked matrix identity. -/
theorem witness (M : Mat n) (l h : ℝ) (p : ℝ → ℝ) (v : ℝ → Fin n → ℝ)
    (k : Fin n) (hl : 0 < l) (order : l ≤ h) (cont : Continuous p)
    (left : p l ≤ 0) (right : 0 ≤ p h)
    (unit : ∀ t, v t k = 1)
    (residual : ∀ t, p t = 0 → ∀ i, ∑ j, M i j * v t j = t * v t i) :
    ∃ t : ℝ, 0 < t ∧ l ≤ t ∧ t ≤ h ∧ Eigen M t := by
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc order cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (p l) (p h) from ⟨left,right⟩)
  refine ⟨t,hl.trans_le ht.1,ht.1,ht.2,fun i => ↑(v t i),⟨k,?_⟩,?_⟩
  · simp [unit]
  · intro i
    have eq := congrArg Complex.ofReal (residual t e i)
    simpa using eq

end LeanCAP.Enclose
