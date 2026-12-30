import LeanCAP.Elimination
open LeanCAP.Classification Set
namespace GlobalCheck
set_option maxHeartbeats 4000000
theorem eq0 (x : ℝ) : (((1)*x^0) ≠ 0 ∧ ((1)*x^2 + (-2)*x^1 + (1)*x^0) / ((1)*x^0) = (0)) ↔ ((1)*x^1 + (-1)*x^0) = 0 := by
  exact reduceRational (v := ((1)*x^1 + (-1)*x^0)) (k := ((1)*x^0)) (m := 2)
    (s := ((0)*x^0)) (t := ((1)*x^0)) (by ring) (by ring) (by ring)
def holds (x : ℝ) : Prop := (((1)*x^0) ≠ 0 ∧ ((1)*x^2 + (-2)*x^1 + (1)*x^0) / ((1)*x^0) = (0))
theorem cell8 : (cell holds (-1) (1)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [eq0]
  intro e
  have w : 0 < (((1)*((1)-x)^1) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((1)*((1)-x)^1) : ℝ) = ((-1)*x^1 + (1)*x^0) := by ring
  linarith
theorem scalarCount : {x : ℝ | (-1) ≤ x ∧ x ≤ (1) ∧ holds x}.encard = 1 := by
  classical
  rw [closedCount (a := (-1)) (b := (1)) holds (by norm_num), cell8, atPoint, atPoint]
  norm_num [holds]

open LeanCAP.Elimination
def model (x y : ℝ) : Prop := ((1)*x^2*y^0 + (-2)*x^1*y^0 + (1)*x^0*y^0) = 0 ∧ ((-1)*x^2*y^0 + (1)*x^0*y^1) = 0
def projection (z : ℝ × ℝ) : ℝ := z.1 + (0)*z.2
noncomputable def recoverY (x : ℝ) : ℝ := ((2)*x^1 + (-1)*x^0)
noncomputable def liftPoint (t : ℝ) := (t - (0)*recoverY t, recoverY t)
theorem section_eq (t : ℝ) : projection (liftPoint t) = t := by
  unfold projection liftPoint
  dsimp
  ring
theorem equivalence (z : ℝ × ℝ) :
    model z.1 z.2 ↔ holds (projection z) ∧ z = liftPoint (projection z) := by
  constructor
  · rcases z with ⟨x,y⟩
    change model x y → _
    rintro ⟨f,k⟩
    let t := projection (x,y)
    have root : ((1)*t^2 + (-2)*t^1 + (1)*t^0) = 0 := by
      refine consequence (u := ((1)*x^0*y^0)) (v := ((0)*x^0*y^0)) ?_ f k
      dsimp [t,projection]
      ring
    have yval : y - recoverY t = 0 := by
      refine consequence (u := ((1)*x^0*y^0)) (v := ((1)*x^0*y^0)) ?_ f k
      dsimp [t,projection,recoverY]
      ring
    change holds t ∧ (x,y) = liftPoint t
    refine ⟨by simpa [holds] using root, ?_⟩
    have hy := sub_eq_zero.mp yval
    unfold liftPoint
    rw [← hy]
    dsimp [t,projection]
    ring_nf
  · rintro ⟨e,hz⟩
    suffices hh : ∀ t, holds t → model (liftPoint t).1 (liftPoint t).2 by
      exact hz.symm ▸ hh (projection z) e
    intro t ht
    have he : ((1)*t^2 + (-2)*t^1 + (1)*t^0) = 0 := by simpa [holds] using ht
    unfold model
    constructor
    · trans ((1)*t^0) * ((1)*t^2 + (-2)*t^1 + (1)*t^0)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]
    · trans ((-1)*t^0) * ((1)*t^2 + (-2)*t^1 + (1)*t^0)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]

theorem leftBound : ∀ x : ℝ, x < (-1) → holds x → False := by
  intro x l e
  have hp : 0 < (-(1)-x) := by linarith
  have he : ((1)*x^2 + (-2)*x^1 + (1)*x^0) = 0 := by simpa [holds] using e
  have eqn : (((1)*(-(1)-x)^2 + (4)*(-(1)-x)^1 + (4)*(-(1)-x)^0) : ℝ) = (1)*((1)*x^2 + (-2)*x^1 + (1)*x^0) := by ring
  have w : 0 < (((1)*(-(1)-x)^2 + (4)*(-(1)-x)^1 + (4)*(-(1)-x)^0) : ℝ) := by positivity
  linarith
theorem rightBound : ∀ x : ℝ, (1) < x → holds x → False := by
  intro x l e
  have hp : 0 < (x-(1)) := by linarith
  have he : ((1)*x^2 + (-2)*x^1 + (1)*x^0) = 0 := by simpa [holds] using e
  have eqn : (((1)*(x-(1))^2) : ℝ) = (1)*((1)*x^2 + (-2)*x^1 + (1)*x^0) := by ring
  have w : 0 < (((1)*(x-(1))^2) : ℝ) := by positivity
  linarith


theorem result : {z : ℝ × ℝ | model z.1 z.2}.encard = 1 := by
  exact (transfer (α := ℝ × ℝ) (a := (-1)) (b := 1) (fun z : ℝ × ℝ => model z.1 z.2) holds projection liftPoint section_eq
    equivalence leftBound rightBound).trans scalarCount
#print axioms result
end GlobalCheck
