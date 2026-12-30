import LeanCAP.Elimination
open LeanCAP.Classification Set
namespace GlobalCheck
set_option maxHeartbeats 4000000
theorem eq0 (x : ℝ) : (((1)*x^0) ≠ 0 ∧ ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) / ((1)*x^0) = (0)) ↔ ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) = 0 := by
  exact reduceRational (v := ((1)*x^0)) (k := ((1)*x^12 + (5)*x^11 + (13/3)*x^10 + (-343/27)*x^9 + (-172/9)*x^8 + (76/9)*x^7 + (560/27)*x^6 + (16/9)*x^5 + (-64/9)*x^4 + (-64/27)*x^3)) (m := 4)
    (s := ((0)*x^0)) (t := ((1)*x^0)) (by ring) (by ring) (by ring)
def scalarRoot (x : ℝ) : Prop := (((1)*x^0) ≠ 0 ∧ ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) / ((1)*x^0) = (0))
def holds (x : ℝ) : Prop := ((((1)*x^0) ≠ 0 ∧ ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) / ((1)*x^0) = (0))) ∧ 0 ≤ ((13/20)*x^3 + (59/60)*x^2 + (-19/30)*x^1 + (-1/10)*x^0) ∧ 0 ≤ ((-13/20)*x^3 + (-59/60)*x^2 + (19/30)*x^1 + (1)*x^0) ∧ 0 ≤ ((13/40)*x^3 + (59/120)*x^2 + (-49/60)*x^1 + (-1/10)*x^0) ∧ 0 ≤ ((-13/40)*x^3 + (-59/120)*x^2 + (49/60)*x^1 + (1)*x^0)
theorem cell9 : (cell holds (-2) (-2/3)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [eq0]
  rintro ⟨e,_⟩
  have w : 0 < (((5/8)*(x-(-2))^3*((-2/3)-x)^1 + (3)*(x-(-2))^2*((-2/3)-x)^2 + (27/8)*(x-(-2))^1*((-2/3)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((5/8)*(x-(-2))^3*((-2/3)-x)^1 + (3)*(x-(-2))^2*((-2/3)-x)^2 + (27/8)*(x-(-2))^1*((-2/3)-x)^3) : ℝ) = ((-1)*x^4 + (-5/3)*x^3 + (4/3)*x^2 + (4/3)*x^1) := by ring
  linarith
theorem cell21 : (cell holds (-2/3) (0)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [eq0]
  rintro ⟨e,_⟩
  have w : 0 < (((9/2)*(x-(-2/3))^3*((0)-x)^1 + (21/2)*(x-(-2/3))^2*((0)-x)^2 + (5)*(x-(-2/3))^1*((0)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((9/2)*(x-(-2/3))^3*((0)-x)^1 + (21/2)*(x-(-2/3))^2*((0)-x)^2 + (5)*(x-(-2/3))^1*((0)-x)^3) : ℝ) = ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) := by ring
  linarith
theorem cell33 : (cell holds (0) (1)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [eq0]
  rintro ⟨e,_⟩
  have w : 0 < (((5)*(x-(0))^3*((1)-x)^1 + (16/3)*(x-(0))^2*((1)-x)^2 + (4/3)*(x-(0))^1*((1)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((5)*(x-(0))^3*((1)-x)^1 + (16/3)*(x-(0))^2*((1)-x)^2 + (4/3)*(x-(0))^1*((1)-x)^3) : ℝ) = ((-1)*x^4 + (-5/3)*x^3 + (4/3)*x^2 + (4/3)*x^1) := by ring
  linarith
theorem cell45 : (cell holds (1) (2)).encard = 0 := by
  apply emptyCell
  intro x l u
  unfold holds
  rw [eq0]
  rintro ⟨e,_⟩
  have w : 0 < (((64/3)*(x-(1))^4 + (40)*(x-(1))^3*((2)-x)^1 + (74/3)*(x-(1))^2*((2)-x)^2 + (5)*(x-(1))^1*((2)-x)^3) : ℝ) := by
    have l' := sub_pos.mpr l
    have u' := sub_pos.mpr u
    positivity
  have k : (((64/3)*(x-(1))^4 + (40)*(x-(1))^3*((2)-x)^1 + (74/3)*(x-(1))^2*((2)-x)^2 + (5)*(x-(1))^1*((2)-x)^3) : ℝ) = ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) := by ring
  linarith
theorem cell57 : (cell holds (0) (2)).encard = 0 := by
  classical
  rw [splitCell (a := (0)) (b := (2)) holds (m := (1)) (by norm_num) (by norm_num), cell33, cell45, atPoint]
  norm_num [holds]
theorem cell61 : (cell holds (-2/3) (2)).encard = 0 := by
  classical
  rw [splitCell (a := (-2/3)) (b := (2)) holds (m := (0)) (by norm_num) (by norm_num), cell21, cell57, atPoint]
  norm_num [holds]
theorem cell65 : (cell holds (-2) (2)).encard = 1 := by
  classical
  rw [splitCell (a := (-2)) (b := (2)) holds (m := (-2/3)) (by norm_num) (by norm_num), cell9, cell61, atPoint]
  norm_num [holds]
theorem scalarCount : {x : ℝ | (-2) ≤ x ∧ x ≤ (2) ∧ holds x}.encard = 1 := by
  classical
  rw [closedCount (a := (-2)) (b := (2)) holds (by norm_num), cell65, atPoint, atPoint]
  norm_num [holds]

open LeanCAP.Elimination
def model (x y : ℝ) : Prop := ((-1)*x^2*y^0 + (-1/2)*x^1*y^1 + (1)*x^1*y^0) = 0 ∧ ((-1/2)*x^1*y^1 + (-1)*x^0*y^2 + (1)*x^0*y^1) = 0
def projection (z : ℝ × ℝ) : ℝ := z.1 + (-2)*z.2
noncomputable def recoverY (x : ℝ) : ℝ := ((13/40)*x^3 + (59/120)*x^2 + (-49/60)*x^1)
noncomputable def liftPoint (t : ℝ) := (t - (-2)*recoverY t, recoverY t)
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
    have root : ((1)*t^4 + (5/3)*t^3 + (-4/3)*t^2 + (-4/3)*t^1) = 0 := by
      refine consequence (u := ((-1)*x^2*y^0 + (17/2)*x^1*y^1 + (-8/3)*x^1*y^0 + (-193/3)*x^0*y^2 + (101/3)*x^0*y^1 + (-4/3)*x^0*y^0)) (v := ((433/6)*x^1*y^1 + (-83/3)*x^1*y^0 + (-16)*x^0*y^2 + (-8/3)*x^0*y^1 + (8/3)*x^0*y^0)) ?_ f k
      dsimp [t,projection]
      ring
    have yval : y - recoverY t = 0 := by
      refine consequence (u := ((13/40)*x^1*y^0 + (-377/60)*x^0*y^1 + (49/60)*x^0*y^0)) (v := ((1001/120)*x^1*y^0 + (-13/5)*x^0*y^1 + (-19/30)*x^0*y^0)) ?_ f k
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
    have he : ((1)*t^4 + (5/3)*t^3 + (-4/3)*t^2 + (-4/3)*t^1) = 0 := by simpa [scalarRoot] using ht
    unfold model
    constructor
    · trans ((-169/320)*t^2 + (-689/960)*t^1 + (19/40)*t^0) * ((1)*t^4 + (5/3)*t^3 + (-4/3)*t^2 + (-4/3)*t^1)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]
    · trans ((-169/800)*t^2 + (-689/2400)*t^1 + (49/80)*t^0) * ((1)*t^4 + (5/3)*t^3 + (-4/3)*t^2 + (-4/3)*t^1)
      · dsimp [liftPoint,recoverY]
        ring
      rw [he,mul_zero]

theorem leftBound : ∀ x : ℝ, x < (-2) → scalarRoot x → False := by
  intro x l e
  have hp : 0 < (-(2)-x) := by linarith
  have he : ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) = 0 := by simpa [scalarRoot] using e
  have eqn : (((1)*(-(2)-x)^4 + (19/3)*(-(2)-x)^3 + (38/3)*(-(2)-x)^2 + (8)*(-(2)-x)^1) : ℝ) = (1)*((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) := by ring
  have w : 0 < (((1)*(-(2)-x)^4 + (19/3)*(-(2)-x)^3 + (38/3)*(-(2)-x)^2 + (8)*(-(2)-x)^1) : ℝ) := by positivity
  linarith
theorem rightBound : ∀ x : ℝ, (2) < x → scalarRoot x → False := by
  intro x l e
  have hp : 0 < (x-(2)) := by linarith
  have he : ((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) = 0 := by simpa [scalarRoot] using e
  have eqn : (((1)*(x-(2))^4 + (29/3)*(x-(2))^3 + (98/3)*(x-(2))^2 + (136/3)*(x-(2))^1 + (64/3)*(x-(2))^0) : ℝ) = (1)*((1)*x^4 + (5/3)*x^3 + (-4/3)*x^2 + (-4/3)*x^1) := by ring
  have w : 0 < (((1)*(x-(2))^4 + (29/3)*(x-(2))^3 + (98/3)*(x-(2))^2 + (136/3)*(x-(2))^1 + (64/3)*(x-(2))^0) : ℝ) := by positivity
  linarith


def region (z : ℝ × ℝ) : Prop :=
  (1/10) ≤ z.1 ∧ z.1 ≤ (1) ∧ (1/10) ≤ z.2 ∧ z.2 ≤ (1)

theorem selection (t : ℝ) : holds t ↔ scalarRoot t ∧ region (liftPoint t) := by
  simp only [holds,scalarRoot,region,liftPoint,recoverY]
  constructor <;> rintro ⟨h,a,b,c,d⟩ <;>
    exact ⟨h, by linarith only [a], by linarith only [b], by linarith only [c], by linarith only [d]⟩

theorem result : {z : ℝ × ℝ | model z.1 z.2 ∧ region z}.encard = 1 := by
  exact (restricted (α := ℝ × ℝ) (a := (-2)) (b := 2)
    (fun z : ℝ × ℝ => model z.1 z.2) region scalarRoot holds projection liftPoint section_eq
    equivalence selection leftBound rightBound).trans scalarCount
#print axioms result
end GlobalCheck
