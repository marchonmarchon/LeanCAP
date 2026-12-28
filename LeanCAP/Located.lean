import LeanCAP.Auto
import LeanCAP.Columns
namespace LeanCAP.Scale
open Cert Fixed Metric Function
variable {n : ℕ}
def bounds (d : Data n) (i : Fin n) (l h : ℤ) :=
  decide (l*D < (wide d i).l * 10^23) && decide ((wide d i).h * 10^23 < h*D) &&
  allF (fun j => decide (0 < (wide d j).l))

theorem located {d : Data n} {i : Fin n} {l h : ℤ} {z : Vec n}
    (b : bounds d i l h = true) (hz : z ∈ closedBall (center d) (dec d.r)) :
    (l:ℝ)/10^23 < z i ∧ z i < (h:ℝ)/10^23 ∧ ∀ j, 0 < z j := by
  simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at b
  have a : (l:ℝ)*D < ((wide d i).l:ℝ)*10^23 := by exact_mod_cast b.1.1
  have c : ((wide d i).h:ℝ)*10^23 < (h:ℝ)*D := by exact_mod_cast b.1.2
  have w := wide_ok hz i
  refine ⟨lt_of_lt_of_le ?_ w.1, lt_of_le_of_lt w.2 ?_,fun j => ?_⟩
  · exact (div_lt_div_iff₀ (by norm_num) dp).mpr a
  · exact (div_lt_div_iff₀ dp (by norm_num)).mpr c
  · have t := of_decide_eq_true (all_true b.2 j)
    exact lt_of_lt_of_le (div_pos (by exact_mod_cast t) dp) (wide_ok hz j).1

theorem autoFold {f : Model n} {k : Fin n} {d : Data (size n)} {l h : ℤ}
    (ok : check (augment f k) d = true)
    (pos : bounds d (Fin.last (n+n)) l h = true) :
    ∃! z, z ∈ closedBall (center d) (dec d.r) ∧ sys (augment f k) z = 0 ∧
      (l:ℝ)/10^23 < z (Fin.last (n+n)) ∧ z (Fin.last (n+n)) < (h:ℝ)/10^23 ∧
      (∀ j, 0 < z j) ∧ Bijective (fderiv ℝ (sys (augment f k)) z) ∧
      TurnAt (border f k) (par n) (base n z) (vel n z) := by
  obtain ⟨z,⟨hz,e,t⟩,_⟩ := certifyFold (matches_auto _ _) ok
  obtain ⟨a,b,c⟩ := located pos hz
  obtain ⟨u,reg⟩ := verify ok
  exact ⟨z,⟨hz,e,a,b,c,reg z hz,t⟩,fun y hy => u.unique ⟨hy.1,hy.2.1⟩ ⟨hz,e⟩⟩
end LeanCAP.Scale
