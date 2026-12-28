import LeanCAP.Auto

namespace LeanCAP.Engine
open Cert Fixed Metric Function
variable {n : ℕ}

/-- A coordinate enclosure with signed endpoints in units of 2^-256. -/
theorem box {d : Data n} {z : Vec n} (h : z ∈ closedBall (center d) (dec d.r))
    (i : Fin n) : dec (d.c i - d.r) ≤ z i ∧ z i ≤ dec (d.c i + d.r) :=
  wide_ok h i

/-- A certificate makes no assumption on the signs of states, tangent or parameter. -/
theorem fold {f : Model n} {k : Fin n} {d : Data (size n)}
    (ok : check (augment f k) d = true) :
    ∃! z, z ∈ closedBall (center d) (dec d.r) ∧ sys (augment f k) z = 0 ∧
      (∀ i, dec (d.c i - d.r) ≤ z i ∧ z i ≤ dec (d.c i + d.r)) ∧
      Bijective (fderiv ℝ (sys (augment f k)) z) ∧
      TurnAt (border f k) (par n) (base n z) (vel n z) := by
  obtain ⟨z,⟨hz,e,t⟩,_⟩ := certifyFold (matches_auto _ _) ok
  obtain ⟨u,reg⟩ := verify ok
  exact ⟨z,⟨hz,e,box hz,reg z hz,t⟩,fun y hy => u.unique ⟨hy.1,hy.2.1⟩ ⟨hz,e⟩⟩

end LeanCAP.Engine
