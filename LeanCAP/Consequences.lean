import LeanCAP.Augmented
namespace LeanCAP.Cert
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : E → Y × ℝ} {P : E →L[ℝ] ℝ} {x v : E}

theorem TurnAt.null_line (h : TurnAt H P x v) (w : E)
    (eq : (fderiv ℝ H x w).1 = 0) : w = (fderiv ℝ H x w).2 • v := by
  apply h.2.2.2.1.1
  rw [map_smul,h.2.2.1]
  exact Prod.ext (by simpa using eq) (by simp)

theorem TurnAt.transverse (h : TurnAt H P x v) (p : E) (hp : P p = 1) :
    ¬ ∃ w, P w = 0 ∧ (fderiv ℝ H x w).1 = (fderiv ℝ H x p).1 := by
  rintro ⟨w,hw,e⟩
  have a := h.null_line (p-w) (by simp [e])
  have b := congrArg P a
  simp [hp,hw,h.2.1] at b

theorem TurnAt.nonzero (h : TurnAt H P x v) : v ≠ 0 := by
  intro bad
  have a := h.2.2.1
  rw [bad,map_zero] at a
  simpa using congrArg Prod.snd a
end LeanCAP.Cert
