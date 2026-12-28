import LeanCAP.Fredholm
open Set Filter Topology
noncomputable section
namespace LeanCAP.Turn
abbrev E := ℝ × ℝ
def X := ContinuousLinearMap.fst ℝ ℝ ℝ
def Y := ContinuousLinearMap.snd ℝ ℝ ℝ
def v : E := (1,0)
def F (z : E) := z.2 - (z.1*z.1 + z.1*z.2 + z.2*z.2)
def H (z : E) := (F z,z.1)
def J (z : E) : E →L[ℝ] E :=
  (Y - ((z.1 • X + z.1 • X) + (z.1 • Y + z.2 • X) + (z.2 • Y + z.2 • Y))).prod X

theorem smooth : ContDiff ℝ 2 H := by unfold H F; fun_prop

theorem jac (z : E) : HasFDerivAt H (J z) z := by
  have a := X.hasFDerivAt (x := z)
  have b := Y.hasFDerivAt (x := z)
  exact (b.sub (((a.mul a).add (a.mul b)).add (b.mul b))).prodMk a

theorem baseJac : HasFDerivAt H (Y.prod X) 0 := by
  simpa [J] using jac 0

theorem hessian : (fderiv ℝ (fderiv ℝ H) 0 v v).1 = -2 := by
  have dh : ContDiffAt ℝ 1 (fderiv ℝ H) 0 :=
    (smooth.contDiffAt).fderiv_right (by norm_num)
  let u := fun t : ℝ => (t,(0:ℝ))
  have du : HasDerivAt u v 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d : HasFDerivAt (fderiv ℝ H) (fderiv ℝ (fderiv ℝ H) 0) (u 0) :=
    (dh.differentiableAt (by norm_num)).hasFDerivAt
  have k := (d.comp_hasDerivAt 0 du).clm_apply (hasDerivAt_const 0 v)
  have h := X.hasFDerivAt.comp_hasDerivAt 0 k
  have e : (X ∘ (fun t => (fderiv ℝ H ∘ u) t v)) = (fun t : ℝ => -2*t) := by
    funext t
    simp [(jac _).fderiv,J,X,Y,u,v]
    ring
  rw [e] at h
  have r' := h.unique ((hasDerivAt_id' (0:ℝ)).const_mul (-2))
  simpa [X] using r'

theorem data : SimpleData Y Y X (ContinuousLinearMap.id ℝ ℝ) v (0,1) := by
  refine ⟨rfl,rfl,rfl,?_,?_,rfl,one_ne_zero⟩
  · rintro ⟨a,b⟩ h _
    change b = 0 at h
    subst b
    exact ⟨a,by simp [v]⟩
  · intro y
    constructor
    · intro h
      exact ⟨0,rfl,h.symm⟩
    · rintro ⟨z,h,rfl⟩
      exact h
end LeanCAP.Turn
