import LeanCAP.BratuModel
import LeanCAP.GridCheck
import LeanCAP.Location
namespace LeanCAP.Cert
open Metric Sparse Function

theorem fullFold :
    ∃! z : Vec 33, z ∈ closedBall (center witness) (dec witness.r) ∧
      sys grid z = 0 ∧ 3.507498378510761777114583 < z 32 ∧ z 32 < 3.507498378510761777114586 ∧
      Bijective (fderiv ℝ (sys grid) z) ∧
      TurnAt (border bratuRow 0) (par 16) (base 16 z) (vel 16 z) := by
  obtain ⟨x,⟨hx,zx,t⟩,_⟩ := certifyFold grid_matches verified
  obtain ⟨⟨y,_,u⟩,reg⟩ := verify verified
  refine ⟨x,⟨hx,zx,(location hx).1,(location hx).2,reg x hx,t⟩,?_⟩
  intro w hw
  exact (u w ⟨hw.1,hw.2.1⟩).trans (u x ⟨hx,zx⟩).symm
end LeanCAP.Cert
