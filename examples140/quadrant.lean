import LeanCAP.Elimination
open LeanCAP.Classification Set
namespace GlobalCheck
set_option maxHeartbeats 4000000
theorem eq0 (x : ℝ) : (((1)*x^0) ≠ 0 ∧ ((1)*x^2 + (-1/2)*x^0) / ((1)*x^0) = (0)) ↔ ((1)*x^2 + (-1/2)*x^0) = 0 := by
  exact reduceRational (v := ((1)*x^0)) (k := ((1)*x^2 + (-1/2)*x^0)) (m := 2)
    (s := ((0)*x^0)) (t := ((1)*x^0)) (by ring) (by ring) (by ring)
def scalarRoot (x : ℝ) : Prop := (((1)*x^0) ≠ 0 ∧ ((1)*x^2 + (-1/2)*x^0) / ((1)*x^0) = (0))
def holds (x : ℝ) : Prop := ((((1)*x^0) ≠ 0 ∧ ((1)*x^2 + (-1/2)*x^0) / ((1)*x^0) = (0))) ∧ 0 ≤ ((1)*x^1) ∧ 0 ≤ ((-1)*x^1 + (1)*x^0) ∧ 0 ≤ ((1)*x^1) ∧ 0 ≤ ((-1)*x^1 + (1)*x^0)
theorem cell9 : (cell holds (-1) (0)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rintro ⟨_,a1,a2,a3,a4⟩
  have l' := sub_pos.mpr l
  have u' := sub_pos.mpr u
  have hp : 0 < (((1)*((0)-x)^1) : ℝ) := by positivity
  have hn : (((1)*((0)-x)^1) : ℝ) = -((1)*x^1) := by ring
  linarith only [hp,hn,a1]
theorem cell19 : (cell holds (0) (1)).encard = 1 := by
  apply oneCell (a := (0)) (b := (1)) holds (fun x => ((1)*x^2 + (-1/2)*x^0)) (by norm_num) (by fun_prop) (by norm_num) (by norm_num)
  · intro x l u
    unfold holds
    rw [eq0]
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    have a1 : 0 ≤ ((1)*x^1) := by
      rw [show ((1)*x^1) = (((1)*(x-(0))^1) : ℝ) by ring]
      positivity
    have a2 : 0 ≤ ((-1)*x^1 + (1)*x^0) := by
      rw [show ((-1)*x^1 + (1)*x^0) = (((1)*((1)-x)^1) : ℝ) by ring]
      positivity
    have a3 : 0 ≤ ((1)*x^1) := by
      rw [show ((1)*x^1) = (((1)*(x-(0))^1) : ℝ) by ring]
      positivity
    have a4 : 0 ≤ ((-1)*x^1 + (1)*x^0) := by
      rw [show ((-1)*x^1 + (1)*x^0) = (((1)*((1)-x)^1) : ℝ) by ring]
      positivity
    rw [and_iff_left (by exact ⟨a1,a2,a3,a4⟩)]
    all_goals constructor <;> intro e <;> linarith
  · intro x y l t u
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    have t' := sub_pos.mpr t
    have e : ((1)*y^2 + (-1/2)*y^0) - ((1)*x^2 + (-1/2)*x^0) = (y-x)*((2)*(x-(0))^1 + (1)*(y-x)^1) := by ring
    rw [e]
    positivity
theorem cell47 : (cell holds (-1) (1)).encard = 1 := by
  classical
  rw [splitCell (a := (-1)) (b := (1)) holds (m := (0)) (by norm_num) (by norm_num), cell9, cell19, atPoint]
  norm_num [holds]
theorem scalarCount : {x : ℝ | (-1) ≤ x ∧ x ≤ (1) ∧ holds x}.encard = 1 := by
  classical
  rw [closedCount (a := (-1)) (b := (1)) holds (by norm_num), cell47, atPoint, atPoint]
  norm_num [holds]

open LeanCAP.Elimination
def model (x y : ℝ) : Prop := ((1)*x^2*y^0 + (1)*x^0*y^2 + (-1)*x^0*y^0) = 0 ∧ ((1)*x^1*y^0 + (-1)*x^0*y^1) = 0
def projection (z : ℝ × ℝ) : ℝ := z.1 + (0)*z.2
noncomputable def recoverY (x : ℝ) : ℝ := ((1)*x^1)
noncomputable def liftPoint (t : ℝ) := (t - (0)*recoverY t, recoverY t)
theorem section_eq (t : ℝ) : projection (liftPoint t) = t := by
  unfold projection liftPoint
  dsimp
  ring
theorem equivalence (z : ℝ × ℝ) :
    model z.1 z.2 ↔ scalarRoot (projection z) ∧ z = liftPoint (projection z) := by
  constructor
  · rcases z with ⟨x,y⟩
    change model x y → _
    rintro ⟨f,k⟩
    let t := projection (x,y)
    have root : ((1)*t^2 + (-1/2)*t^0) = 0 := by
      refine consequence (u := ((1/2)*x^0*y^0)) (v := ((1/2)*x^1*y^0 + (1/2)*x^0*y^1)) ?_ f k
      dsimp [t,projection]
      ring
    have yval : y - recoverY t = 0 := by
      refine consequence (u := ((0)*x^0*y^0)) (v := ((-1)*x^0*y^0)) ?_ f k
      dsimp [t,projection,recoverY]
      ring
    change scalarRoot t ∧ (x,y) = liftPoint t
    refine ⟨by simpa [scalarRoot] using root, ?_⟩
    have hy := sub_eq_zero.mp yval
    unfold liftPoint
    rw [← hy]
    dsimp [t,projection]
    ring_nf
  · rintro ⟨e,hz⟩
    suffices hh : ∀ t, scalarRoot t → model (liftPoint t).1 (liftPoint t).2 by
      exact hz.symm ▸ hh (projection z) e
    intro t ht
    have he : ((1)*t^2 + (-1/2)*t^0) = 0 := by simpa [scalarRoot] using ht
    unfold model
    constructor
    · trans ((2)*t^0) * ((1)*t^2 + (-1/2)*t^0)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]
    · trans ((0)*t^0) * ((1)*t^2 + (-1/2)*t^0)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]

theorem leftBound : ∀ x : ℝ, x < (-1) → scalarRoot x → False := by
  intro x l e
  have hp : 0 < (-(1)-x) := by linarith
  have he : ((1)*x^2 + (-1/2)*x^0) = 0 := by simpa [scalarRoot] using e
  have eqn : (((1)*(-(1)-x)^2 + (2)*(-(1)-x)^1 + (1/2)*(-(1)-x)^0) : ℝ) = (1)*((1)*x^2 + (-1/2)*x^0) := by ring
  have w : 0 < (((1)*(-(1)-x)^2 + (2)*(-(1)-x)^1 + (1/2)*(-(1)-x)^0) : ℝ) := by positivity
  linarith
theorem rightBound : ∀ x : ℝ, (1) < x → scalarRoot x → False := by
  intro x l e
  have hp : 0 < (x-(1)) := by linarith
  have he : ((1)*x^2 + (-1/2)*x^0) = 0 := by simpa [scalarRoot] using e
  have eqn : (((1)*(x-(1))^2 + (2)*(x-(1))^1 + (1/2)*(x-(1))^0) : ℝ) = (1)*((1)*x^2 + (-1/2)*x^0) := by ring
  have w : 0 < (((1)*(x-(1))^2 + (2)*(x-(1))^1 + (1/2)*(x-(1))^0) : ℝ) := by positivity
  linarith


def region (z : ℝ × ℝ) : Prop :=
  (0) ≤ z.1 ∧ z.1 ≤ (1) ∧ (0) ≤ z.2 ∧ z.2 ≤ (1)

theorem selection (t : ℝ) : holds t ↔ scalarRoot t ∧ region (liftPoint t) := by
  simp only [holds,scalarRoot,region,liftPoint,recoverY]
  constructor <;> rintro ⟨h,a,b,c,d⟩ <;>
    exact ⟨h, by linarith only [a], by linarith only [b], by linarith only [c], by linarith only [d]⟩

theorem result : {z : ℝ × ℝ | model z.1 z.2 ∧ region z}.encard = 1 := by
  exact (restricted (α := ℝ × ℝ) (a := (-1)) (b := 1)
    (fun z : ℝ × ℝ => model z.1 z.2) region scalarRoot holds projection liftPoint section_eq
    equivalence selection leftBound rightBound).trans scalarCount
#print axioms result
end GlobalCheck
