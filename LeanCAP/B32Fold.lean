import LeanCAP.B32Cells
import LeanCAP.B32Rows
import LeanCAP.Located
namespace LeanCAP.Scale.B32
open Cert Function Metric
set_option maxRecDepth 20000

theorem checked : check grid data = true :=
  sparseCheck (by decide +kernel) cells pattern_ok rows

theorem enclosure : bounds data (Fin.last 64) 351215155227051274976275 351215155227051274976276 = true := by
  decide +kernel

theorem fold :
    ∃! z : Vec 65, z ∈ closedBall (center data) (dec data.r) ∧ sys grid z = 0 ∧
      3.51215155227051274976275 < z 64 ∧ z 64 < 3.51215155227051274976276 ∧
      (∀ j, 0 < z j) ∧ Bijective (fderiv ℝ (sys grid) z) ∧
      TurnAt (border model 0) (par 32) (base 32 z) (vel 32 z) := by
  have h := autoFold (f := model) (k := 0) checked enclosure
  norm_num only [Int.cast_ofNat,show (351215155227051274976275:ℝ)/10^23 = 3.51215155227051274976275 by norm_num,
    show (351215155227051274976276:ℝ)/10^23 = 3.51215155227051274976276 by norm_num] at h ⊢
  exact h
end LeanCAP.Scale.B32
