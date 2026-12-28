import LeanCAP.RDCells
import LeanCAP.RDRows
import LeanCAP.Located
namespace LeanCAP.Scale.RD
open Cert Function Metric
set_option maxRecDepth 20000

theorem checked : check grid data = true :=
  sparseCheck (by decide +kernel) cells pattern_ok rows

theorem enclosure : bounds data (Fin.last 20) 2754006947097353158833 2754006947097353158834 = true := by
  decide +kernel

theorem fold :
    ∃! z : Vec 21, z ∈ closedBall (center data) (dec data.r) ∧ sys grid z = 0 ∧
      0.02754006947097353158833 < z 20 ∧ z 20 < 0.02754006947097353158834 ∧
      (∀ j, 0 < z j) ∧ Bijective (fderiv ℝ (sys grid) z) ∧
      TurnAt (border model 0) (par 10) (base 10 z) (vel 10 z) := by
  have h := autoFold (f := model) (k := 0) checked enclosure
  norm_num only [Int.cast_ofNat,show (2754006947097353158833:ℝ)/10^23 = 0.02754006947097353158833 by norm_num,
    show (2754006947097353158834:ℝ)/10^23 = 0.02754006947097353158834 by norm_num] at h ⊢
  exact h
end LeanCAP.Scale.RD
