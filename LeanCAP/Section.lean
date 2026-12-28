import LeanCAP.System
namespace LeanCAP.PAL
open Cert Sparse Fixed Metric Function Set
variable {n : ℕ}
structure Piece (n : ℕ) where
  d : Data (n+1)
  lo : ℤ
  hi : ℤ
def shifted (C : Piece n) (a : Fin (n+1) → Box) (k : Fin (n+1)) :=
  if k = Fin.last n then sub (a k) ⟨C.lo,C.hi⟩ else a k
def test (G : Sys (n+1)) (C : Piece n) :=
  decide (0 < C.d.r) && decide (C.lo < C.hi) && valid G C.d &&
  allF (fun i => decide (4*mag (dot (C.d.B i) fun k =>
    some (shifted C (fun j => ((G j).box (middle C.d)).getD (point 0)) k)) ≤ C.d.r) &&
    decide (2*(List.ofFn fun j => mag (defect G C.d i j)).sum ≤ D))
def link (A B : Piece n) :=
  decide (A.hi = B.lo) && allF fun i =>
    decide (2*|A.d.c i-B.d.c i| + A.d.r ≤ 2*B.d.r)
def chain (G : Sys (n+1)) (C : Piece n) : List (Piece n) → Bool
  | [] => test G C
  | A::l => test G C && link C A && chain G A l

noncomputable section
def target (n : ℕ) (s : ℝ) : Vec (n+1) := s • Formula.axis (Fin.last n)
def span (C : Piece n) := Icc (dec C.lo) (dec C.hi)
def inBox (C : Piece n) := closedBall (center C.d) (dec C.d.r)

theorem estimates {G : Sys (n+1)} {C : Piece n} (h : test G C = true) :
    0 < dec C.d.r ∧ dec C.lo < dec C.hi ∧
    (∀ s ∈ span C, ‖mat C.d (sys G (center C.d) - target n s)‖ ≤ dec C.d.r/4) ∧
    ∀ x ∈ inBox C, ‖ContinuousLinearMap.id ℝ _ - (mat C.d).comp (fderiv ℝ (sys G) x)‖ ≤ 1/2 := by
  let d := C.d
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have ok (k : Fin (n+1)) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true h.1.2 k)
  have row (i : Fin (n+1)) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true h.2 i)
  have dr : 0 < dec d.r := div_pos (by exact_mod_cast h.1.1.1) dp
  refine ⟨dr,div_lt_div_of_pos_right (by exact_mod_cast h.1.1.2) dp,?_,?_⟩
  · intro s hs
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ dec d.r/4)).mpr
    intro i
    rw [Real.norm_eq_abs,mat_apply]
    let a := fun j => ((G j).box (middle d)).getD (point 0)
    have hb (k) : Holds (shifted C a k) ((sys G (center d) - target n s) k) := by
      have hk : Holds (a k) (sys G (center d) k) :=
        box_ok (fun j => exact_ok (d.c j)) (ok k).1
      by_cases e : k = Fin.last n
      · simp only [shifted,e,↓reduceIte,Pi.sub_apply,target,Pi.smul_apply,Formula.axis,
          smul_eq_mul,mul_one]
        subst k
        exact hk.sub (show Holds ⟨C.lo,C.hi⟩ s from hs)
      · simpa [shifted,e,target,Formula.axis] using hk
    let m := dot (d.B i) (fun k => some (shifted C a k))
    have mb : Holds m (∑ k, dec (d.B i k)*((sys G (center d) - target n s) k)) :=
      dot_ok (a := fun k => some (shifted C a k)) hb
    apply (mag_ok mb).trans
    have a1 : 4*(mag m:ℝ) ≤ d.r := by exact_mod_cast of_decide_eq_true (row i).1
    unfold dec
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) dp.le
  · intro x hx
    apply op
    intro i
    have b (j : Fin (n+1)) : Holds (defect G d i j)
        ((ContinuousLinearMap.id ℝ (Vec (n+1)) - (mat d).comp (fderiv ℝ (sys G) x))
          (Formula.axis j) i) := by
      rw [ContinuousLinearMap.sub_apply,Pi.sub_apply,ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply,mat_apply]
      apply Holds.sub
      · simpa [Formula.axis] using pt (if i = j then 1 else 0)
      · unfold sys
        rw [fderiv_pi (fun k => (G k).real.smooth.differentiable (by norm_num) x)]
        exact dot_ok fun k => jac_ok hx j (all_true (ok k).2 j)
    apply (Finset.sum_le_sum fun j _ => mag_ok (b j)).trans
    have a := of_decide_eq_true (row i).2
    rw [List.sum_ofFn] at a
    have t : 2*(∑ j, (mag (defect G d i j):ℝ)) ≤ D := by exact_mod_cast a
    unfold dec
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ dp]
    linarith
end
end LeanCAP.PAL
