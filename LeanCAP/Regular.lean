import LeanCAP.Box
import LeanCAP.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.MeanValue
open Function Set Metric
namespace LeanCAP.Cert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
omit [CompleteSpace E] in
theorem nonsingular (B A : E →L[ℝ] E)
    (h : ‖ContinuousLinearMap.id ℝ E - B.comp A‖ ≤ 1/2) :
    Bijective A ∧ Injective B := by
  let L := B.comp A
  have inj : Injective L := by
    intro x y eq
    have z : L (x-y) = 0 := by rw [map_sub,eq,sub_self]
    have g := (ContinuousLinearMap.id ℝ E - L).le_opNorm (x-y)
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply,z,sub_zero] at g
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
      linarith [g.trans (mul_le_mul_of_nonneg_right h (norm_nonneg (x-y)))]))
  have sur : Surjective L := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj
  have ia : Injective A := fun _ _ e => inj (congrArg B e)
  have ib : Surjective B := fun y => by obtain ⟨x,hx⟩ := sur y; exact ⟨A x,hx⟩
  exact ⟨⟨ia,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp ia⟩,
    (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mpr ib⟩

theorem regularZero (F : E → E) (B : E →L[ℝ] E) (c : E) (r : ℝ)
    (hr : 0 < r) (hf : Differentiable ℝ F) (res : ‖B (F c)‖ ≤ r/4)
    (bound : ∀ x ∈ closedBall c r,
      ‖ContinuousLinearMap.id ℝ E - B.comp (fderiv ℝ F x)‖ ≤ 1/2) :
    (∃! x, x ∈ closedBall c r ∧ F x = 0) ∧
    ∀ x ∈ closedBall c r, Bijective (fderiv ℝ F x) := by
  let T := fun x => x - B (F x)
  let S := closedBall c r
  have der (x : E) : HasFDerivAt T
      (ContinuousLinearMap.id ℝ E - B.comp (fderiv ℝ F x)) x :=
    (hasFDerivAt_id x).sub (B.hasFDerivAt.comp x (hf x).hasFDerivAt)
  have lip (x) (hx : x ∈ S) (y) (hy : y ∈ S) : dist (T x) (T y) ≤ (1/2:ℝ)*dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (der z).differentiableAt) (fun z hz => by rw [(der z).fderiv]; exact bound z hz)
      (convex_closedBall c r) hy hx
  have hc : c ∈ S := mem_closedBall_self hr.le
  have maps : MapsTo T S S := by
    intro x hx
    apply mem_closedBall.mpr
    have a : dist (T c) c ≤ r/4 := by simpa [T,dist_eq_norm] using res
    linarith [dist_triangle (T x) (T c) c,lip x hx c hc,mem_closedBall.mp hx]
  have con : ContractingWith ⟨1/2,by norm_num⟩ (maps.restrict T S S) :=
    ⟨by change (1/2:ℝ) < 1; norm_num,LipschitzWith.of_dist_le_mul fun x y => lip _ x.property _ y.property⟩
  have ib := (nonsingular _ _ (bound c hc)).2
  have iffT (x) : T x = x ↔ F x = 0 := by simp [T,← ib.eq_iff (a := F x) (b := 0)]
  obtain ⟨x,hx,fx,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps con hc (edist_ne_top _ _)
  refine ⟨⟨x,⟨hx,(iffT x).mp fx⟩,?_⟩,fun y hy => (nonsingular _ _ (bound y hy)).1⟩
  rintro y ⟨hy,fy⟩
  exact congrArg Subtype.val (con.fixedPoint_unique' (x := ⟨y,hy⟩) (y := ⟨x,hx⟩)
    (Subtype.ext ((iffT _).mpr fy)) (Subtype.ext fx))
end LeanCAP.Cert
