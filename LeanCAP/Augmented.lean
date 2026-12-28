import LeanCAP.Fredholm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open Function Set
namespace LeanCAP.Cert
variable {E Y X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace E] [CompleteSpace Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y]

omit [CompleteSpace E] [CompleteSpace Y] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] in
def TurnAt (H : E → Y × ℝ) (P : E →L[ℝ] ℝ) (x v : E) : Prop :=
  (H x).1 = 0 ∧ P v = 0 ∧ fderiv ℝ H x v = (0,1) ∧ Bijective (fderiv ℝ H x) ∧
  ∃ (u : ℝ → E) (U : Set E) (a b height : ℝ), IsOpen U ∧ x ∈ U ∧ u (H x).2 = x ∧
    deriv u (H x).2 = v ∧ P (deriv (deriv u) (H x).2) ≠ 0 ∧
    (Fold (P ∘ u) a b (H x).2 height ∨ Fold ((-P) ∘ u) a b (H x).2 height) ∧
    ∀ t ∈ Icc a b, ContDiffAt ℝ 2 u t ∧ u t ∈ U ∧
      ∀ y ∈ U, H y = (0,t) ↔ y = u t

theorem augmented (H : E → Y × ℝ) (P : E →L[ℝ] ℝ) (G : X → X)
    (U V : X →L[ℝ] E) (W : X →L[ℝ] Y × Y × ℝ)
    (dim : Module.finrank ℝ E = Module.finrank ℝ (Y × ℝ))
    (onto : Bijective W) (lift : ∀ a b, P b = 0 → ∃ w, U w = a ∧ V w = b)
    (state : ∀ z, P (V z) = 0)
    (smooth : ContDiff ℝ 2 H)
    (form : ∀ z, W (G z) = ((H (U z)).1, fderiv ℝ H (U z) (V z) - (0,1)))
    (z : X) (zero : G z = 0) (dg : DifferentiableAt ℝ G z)
    (reg : Bijective (fderiv ℝ G z)) : TurnAt H P (U z) (V z) := by
  have eq := form z
  rw [zero,map_zero] at eq
  have hz : (H (U z)).1 = 0 := congrArg Prod.fst eq.symm
  have dv : fderiv ℝ H (U z) (V z) = (0,1) := sub_eq_zero.mp (congrArg Prod.snd eq.symm)
  have h1 := ((smooth.differentiable (by norm_num)) (U z)).hasFDerivAt
  have h2 : ContDiff ℝ 1 (fderiv ℝ H) := smooth.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable (by norm_num)) (U z)).hasFDerivAt
  have L := (h1.comp z U.hasFDerivAt).fst.prodMk
    (((h3.comp z U.hasFDerivAt).clm_apply V.hasFDerivAt).sub_const ((0,1) : Y × ℝ))
  have R := W.hasFDerivAt.comp z dg.hasFDerivAt
  have iden := R.unique (L.congr_of_eventuallyEq (Filter.Eventually.of_forall form))
  have act (w : X) : W (fderiv ℝ G z w) =
      ((fderiv ℝ H (U z) (U w)).1,
       fderiv ℝ H (U z) (V w) + fderiv ℝ (fderiv ℝ H) (U z) (U w) (V z)) :=
    DFunLike.congr_fun iden w
  have sur : Surjective (fderiv ℝ H (U z)) := by
    rintro ⟨y,t⟩
    obtain ⟨p,hp⟩ := onto.2 (y,0)
    obtain ⟨w,hw⟩ := reg.2 p
    have a := act w
    rw [hw,hp] at a
    have b : (fderiv ℝ H (U z) (U w)).1 = y := congrArg Prod.fst a.symm
    refine ⟨U w + (t-(fderiv ℝ H (U z) (U w)).2) • V z,?_⟩
    rw [map_add,map_smul,dv]
    ext <;> simp [b]
  have bij : Bijective (fderiv ℝ H (U z)) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (fderiv ℝ H (U z)).toLinearMap)).mpr sur,sur⟩
  obtain ⟨e,he⟩ := invert _ bij
  have tv : tangent e = V z := by
    apply e.injective
    rw [tangent,e.apply_symm_apply]
    exact dv.symm.trans (DFunLike.congr_fun he.symm _)
  have nz : P (acceleration H (U z) e) ≠ 0 := by
    intro bad
    obtain ⟨w,hw,hv⟩ := lift (V z) _ bad
    have a := act w
    rw [hw,hv,dv,← he] at a
    simp only [acceleration,ContinuousLinearEquiv.coe_coe,e.apply_symm_apply,tv,
      neg_add_cancel,Prod.mk_zero_zero] at a
    have ww : w = 0 := reg.1 (onto.1 (by rw [a,map_zero,map_zero]))
    rw [ww,map_zero] at hw
    rw [← hw,map_zero] at dv
    simpa using congrArg Prod.snd dv
  have base : H (U z) = (0,(H (U z)).2) := Prod.ext hz rfl
  have der : HasFDerivAt H e.toContinuousLinearMap (U z) := he.symm ▸ h1
  refine ⟨hz,state z,dv,bij,?_⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · obtain ⟨u,S,a,b,m,o,i,j,k,l,f,g⟩ := simpleFold (-P) base smooth.contDiffAt der
      (by simp [tv,state]) (by simpa using neg)
    exact ⟨u,S,a,b,m,o,i,j,k.trans tv,by rw [l]; exact nz,.inr f,g⟩
  · obtain ⟨u,S,a,b,m,o,i,j,k,l,f,g⟩ := simpleFold P base smooth.contDiffAt der
      (by rw [tv,state]) pos
    exact ⟨u,S,a,b,m,o,i,j,k.trans tv,by rw [l]; exact nz,.inl f,g⟩
end LeanCAP.Cert
