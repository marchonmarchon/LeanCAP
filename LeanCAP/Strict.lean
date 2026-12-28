import LeanCAP.Maximum
import LeanCAP.Through
namespace LeanCAP.PAL
open Cert Sparse Real Metric Set
theorem top {x : Vec 17} {v : X} (p : 0 < x 16) (sx : sol x)
    (pos : ∀ i, 0 < v i) (null : ∀ i, lap v i = x 16 * exp (state x i) * v i)
    (y : Vec 17) (sy : sol y) (ge : x 16 ≤ y 16) : y = x := by
  let gap := fun i => v i * (y 16 * exp (state y i) -
    x 16 * exp (state x i) * (state y i - state x i + 1))
  have total : ∑ i, gap i = 0 := by
    have eq (i) : gap i = (v i * lap (state y) i - state y i * lap v i) -
        (v i * lap (state x) i - state x i * lap v i) := by
      unfold gap
      rw [sx i,sy i,null i]
      ring
    simp only [eq,Finset.sum_sub_distrib,green v (state y),green v (state x),sub_self]
  have a (i : Fin 16) : x 16 * exp (state x i) * exp (state y i - state x i) = x 16 * exp (state y i) := by
    rw [mul_assoc,← Real.exp_add,add_sub_cancel]
  have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ gap i := by
    apply mul_nonneg (pos i).le
    apply sub_nonneg.mpr
    apply le_trans _ (mul_le_mul_of_nonneg_right ge (exp_pos (state y i)).le)
    rw [← a i]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_pos p (exp_pos _)).le
  have z := (Finset.sum_eq_zero_iff_of_nonneg nn).mp total
  have st (i) : state y i = state x i := by
    by_contra bad
    have t := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr bad))
      (mul_pos p (exp_pos (state x i)))
    rw [a i] at t
    exact (mul_pos (pos i) (sub_pos.mpr (t.trans_le (mul_le_mul_of_nonneg_right ge
      (exp_pos (state y i)).le)))).ne' (z i (Finset.mem_univ i))
  have pr : y 16 = x 16 := by
    have b := (mul_eq_zero.mp (z 0 (Finset.mem_univ 0))).resolve_left (pos 0).ne'
    rw [st,sub_self,zero_add,mul_one] at b
    exact mul_right_cancel₀ (exp_pos _).ne' (sub_eq_zero.mp b)
  funext i
  exact Fin.lastCases (motive := fun j => y j = x j) pr st i

namespace BratuData
theorem maximum :
    ∃ u, Covers G p0 rest u ∧
      ∃ t ∈ Ioo (dec p1.lo) (dec p1.hi), sol (u t) ∧
        3.507498378510761777114583 < u t 16 ∧ u t 16 < 3.507498378510761777114586 ∧
        (∀ y, sol y → y ≠ u t → y 16 < u t 16) ∧
        ∀ s ∈ Icc (dec p0.lo) (finish p0 rest), s ≠ t → u s 16 < u t 16 := by
  obtain ⟨u,c,inj,path,t,ht,z,hz,hg,e,lo,hi,_⟩ := through
  have mem := (c.parts p1 (by simp [rest])).2 (Ioo_subset_Icc_self ht)
  have so := (sol_iff _).mp (path t mem).1
  have mx (y) (sy : sol y) (ne : y ≠ u t) : y 16 < u t 16 := by
    by_contra! h
    apply ne
    apply top (by linarith) so (positive z hz) _ _ sy h
    rw [e]
    exact null_eq z hg
  exact ⟨u,c,t,ht,so,lo,hi,mx,fun s hs ne =>
    mx _ ((sol_iff _).mp (path s hs).1) (fun k => ne (inj hs mem k))⟩
end BratuData
end LeanCAP.PAL
