import LeanCAP.Inverse
import LeanCAP.Banach
open Set Function
namespace LeanCAP
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace E] [CompleteSpace Y]

/-- State directions are ker P. The functional ψ represents the cokernel. -/
structure SimpleData (D : E →L[ℝ] Y) (P L : E →L[ℝ] ℝ) (ψ : Y →L[ℝ] ℝ)
    (v w : E) : Prop where
  state : P v = 0
  null : D v = 0
  unit : L v = 1
  kernel : ∀ z, P z = 0 → D z = 0 → ∃ t : ℝ, z = t • v
  image : ∀ y, ψ y = 0 ↔ ∃ z, P z = 0 ∧ D z = y
  lift : P w = 1
  transverse : ψ (D w) ≠ 0

variable {D : E →L[ℝ] Y} {P L : E →L[ℝ] ℝ} {ψ : Y →L[ℝ] ℝ} {v w : E}
omit [CompleteSpace E] [CompleteSpace Y] in
theorem SimpleData.project (C : SimpleData D P L ψ v w) (z : E) :
    ψ (D z) = P z * ψ (D w) := by
  have h := (C.image (D (z - P z • w))).mpr ⟨_,by simp [C.lift],rfl⟩
  simpa [map_sub,map_smul,sub_eq_zero] using h

theorem SimpleData.border (C : SimpleData D P L ψ v w) :
    ∃ e : E ≃L[ℝ] Y × ℝ, e.toContinuousLinearMap = D.prod L ∧ tangent e = v := by
  have trivial (z) (dz : D z = 0) (lz : L z = 0) : z = 0 := by
    have a := C.project z
    rw [dz,map_zero] at a
    obtain ⟨t,rfl⟩ := C.kernel z ((mul_eq_zero.mp a.symm).resolve_right C.transverse) dz
    simp [C.unit] at lz
    simp [lz]
  have hi : Injective (D.prod L) := by
    intro x y h
    change (D x,L x) = (D y,L y) at h
    exact sub_eq_zero.mp (trivial _ (by rw [map_sub,(Prod.mk.inj h).1,sub_self])
      (by rw [map_sub,(Prod.mk.inj h).2,sub_self]))
  have sur : Surjective (D.prod L) := by
    rintro ⟨y,s⟩
    let t := ψ y / ψ (D w)
    have a : ψ (y - t • D w) = 0 := by
      simp [t,div_mul_cancel₀ _ C.transverse]
    obtain ⟨z,_,hz⟩ := (C.image _).mp a
    let u := z + t • w
    have hu : D u = y := by simp [u,hz]
    refine ⟨u + (s - L u) • v,?_⟩
    ext <;> simp [hu,C.unit,C.null]
  obtain ⟨e,he⟩ := invert _ ⟨hi,sur⟩
  refine ⟨e,he,e.injective ?_⟩
  rw [tangent,e.apply_symm_apply]
  change _ = e.toContinuousLinearMap v
  rw [he]
  simp [C.unit,C.null]

/-- Classical nondegeneracy in joint coordinates. The first component of H is F. -/
theorem fredholmFold (C : SimpleData D P L ψ v w)
    {H : E → Y × ℝ} {x : E} {s : ℝ}
    (base : H x = (0,s)) (smooth : ContDiffAt ℝ 2 H x)
    (jac : HasFDerivAt H (D.prod L) x)
    (quad : ψ ((fderiv ℝ (fderiv ℝ H) x v v).1) ≠ 0) :
    ∃ (u : ℝ → E) (U : Set E) (a b height : ℝ), IsOpen U ∧ x ∈ U ∧ u s = x ∧
      deriv u s = v ∧ P (deriv (deriv u) s) =
        -ψ ((fderiv ℝ (fderiv ℝ H) x v v).1) / ψ (D w) ∧
      (Fold (P ∘ u) a b s height ∨ Fold ((-P) ∘ u) a b s height) ∧
      ∀ t ∈ Icc a b, ContDiffAt ℝ 2 u t ∧ u t ∈ U ∧
        ∀ y ∈ U, H y = (0,t) ↔ y = u t := by
  obtain ⟨e,he,hv⟩ := C.border
  have der : HasFDerivAt H e.toContinuousLinearMap x := he.symm ▸ jac
  have eq : D (acceleration H x e) = -((fderiv ℝ (fderiv ℝ H) x v v).1) := by
    have a := e.apply_symm_apply (-(fderiv ℝ (fderiv ℝ H) x v v))
    unfold acceleration
    rw [hv]
    change (D.prod L _).1 = _
    rw [← he]
    exact congrArg Prod.fst a
  have val : P (acceleration H x e) = -ψ ((fderiv ℝ (fderiv ℝ H) x v v).1) / ψ (D w) := by
    rw [eq_div_iff C.transverse,← C.project,eq,map_neg]
  have nz : P (acceleration H x e) ≠ 0 := val.symm ▸ div_ne_zero (neg_ne_zero.mpr quad) C.transverse
  rcases lt_or_gt_of_ne nz with neg|pos
  · obtain ⟨u,U,a,b,m,o,i,j,k,l,f,g⟩ := simpleFold (-P) base smooth der
      (by simp [hv,C.state]) (by simpa using neg)
    exact ⟨u,U,a,b,m,o,i,j,k.trans hv,(congrArg P l).trans val,.inr f,g⟩
  · obtain ⟨u,U,a,b,m,o,i,j,k,l,f,g⟩ := simpleFold P base smooth der
      (by simp [hv,C.state]) pos
    exact ⟨u,U,a,b,m,o,i,j,k.trans hv,(congrArg P l).trans val,.inl f,g⟩
end LeanCAP
