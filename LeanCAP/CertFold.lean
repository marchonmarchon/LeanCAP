import LeanCAP.Pack
import LeanCAP.System
namespace LeanCAP.Cert
open Sparse Function Metric
variable {n : ℕ}
abbrev Model (n : ℕ) := Fin n → Code (n+1)
noncomputable def border (f : Model n) (k : Fin n) (x : Vec (n+1)) : Vec n × ℝ :=
  (fun i => (f i).real.eval x,x k.castSucc)

theorem smooth (f : Model n) (k : Fin n) : ContDiff ℝ 2 (border f k) :=
  (contDiff_pi.mpr (fun i => (f i).real.smooth)).prodMk
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) k.castSucc).contDiff

theorem action (f : Model n) (k : Fin n) (x v : Vec (n+1)) :
    fderiv ℝ (border f k) x v =
    (fun i => ((f i).real.diff v).eval x,v k.castSucc) := by
  have h := (hasFDerivAt_pi (φ := fun i => (f i).real.eval)).mpr
    (fun i => ((f i).real.smooth.differentiable (by norm_num) x).hasFDerivAt)
  let p := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) k.castSucc)
  have d : HasFDerivAt (border f k) _ x := h.prodMk p.hasFDerivAt
  rw [d.fderiv]
  simp only [Formula.deriv]
  rfl

structure Matches (f : Model n) (k : Fin n) (G : Sys (size n)) : Prop where
  primal : ∀ z i, sys G z (left i) = (f i).real.eval (base n z)
  dual : ∀ z i, sys G z (right i) = ((f i).real.diff (vel n z)).eval (base n z)
  scale : ∀ z, sys G z (Fin.last (n+n)) = z (right k) - 1

theorem certifyFold {f : Model n} {k : Fin n} {G : Sys (size n)} {d : Data (size n)}
    (m : Matches f k G) (ok : check G d = true) :
    ∃! z, z ∈ closedBall (center d) (dec d.r) ∧ sys G z = 0 ∧
      TurnAt (border f k) (par n) (base n z) (vel n z) := by
  obtain ⟨⟨z,⟨hz,hg⟩,uniq⟩,reg⟩ := verify ok
  refine ⟨z,⟨hz,hg,?_⟩,fun y h => uniq y ⟨h.1,h.2.1⟩⟩
  apply augmented _ _ (sys G) _ _ (unpack n) (by simp [Vec,Module.finrank_prod]) (bij n)
    pack_lift (fun w => velp w) (smooth f k) _ z hg _ (reg z hz)
  swap
  · exact differentiableAt_pi.mpr fun i =>
      ((G i).real.smooth.differentiable (by norm_num)) z
  · intro w
    rw [action]
    refine Prod.ext (funext (m.primal w)) (Prod.ext ?_ ?_)
    · change (fun i => sys G w (right i)) = (fun i =>
        ((f i).real.diff (vel n w)).eval (base n w)) - (0 : Vec n)
      rw [sub_zero]; exact funext (m.dual w)
    · change sys G w (Fin.last (n+n)) = vel n w k.castSucc - 1
      rw [vell,m.scale]
end LeanCAP.Cert
