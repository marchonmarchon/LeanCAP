import LeanCAP.Auto
namespace LeanCAP.Cert
open Sparse Code Fixed Metric
/-- Test the generic path on x² − λ = 0, with no handwritten derivative. -/
def parabola : Model 1 := fun _ =>
  plus (times (var 0) (var 0)) (times (const (-1)) (var 1))
def smallData : Data 3 where
  c := ![0,D,0]
  B := ![![0,D/2,0],![0,0,D],![-D,0,0]]
  r := D/64

theorem small_ok : check (augment parabola 0) smallData = true := by decide +kernel
theorem small_fold :
    ∃! z, z ∈ closedBall (center smallData) (dec smallData.r) ∧
      sys (augment parabola 0) z = 0 ∧ TurnAt (border parabola 0) (par 1) (base 1 z) (vel 1 z) :=
  certifyFold (matches_auto _ _) small_ok
end LeanCAP.Cert
