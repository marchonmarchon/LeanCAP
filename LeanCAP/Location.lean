import LeanCAP.Witness
import LeanCAP.Dot
namespace LeanCAP.Cert
open Metric Fixed
set_option maxRecDepth 5000
theorem lo : 3507498378510761777114583 * D < (witness.c 32 - witness.r) * 10^24 := by decide +kernel
theorem hi : (witness.c 32 + witness.r) * 10^24 < 3507498378510761777114586 * D := by decide +kernel

theorem location {x : Vec 33} (h : x ∈ closedBall (center witness) (dec witness.r)) :
    3.507498378510761777114583 < x 32 ∧ x 32 < 3.507498378510761777114586 := by
  have b := wide_ok h 32
  have l : (3507498378510761777114583:ℝ)*D < ((witness.c 32:ℝ)-witness.r)*10^24 :=
    by exact_mod_cast lo
  have u : ((witness.c 32:ℝ)+witness.r)*10^24 < 3507498378510761777114586*D :=
    by exact_mod_cast hi
  simp only [Holds,Interval.Has,val,wide,Int.cast_sub,Int.cast_add] at b
  exact ⟨lt_of_lt_of_le ((lt_div_iff₀ dp).mpr (by norm_num; linarith)) b.1,
    lt_of_le_of_lt b.2 ((div_lt_iff₀ dp).mpr (by norm_num; linarith))⟩
end LeanCAP.Cert
