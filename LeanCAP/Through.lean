import LeanCAP.FullFold
import LeanCAP.BPass
import LeanCAP.Stitch
namespace LeanCAP.PAL.BratuData
open Cert Fixed Sparse Metric Set
noncomputable section
def xBox (i : Fin 17) := wide witness (if h : i.val < 16 then left ⟨i.val,h⟩ else Fin.last 32)
def phaseBox := (phase.box xBox).getD (point 0)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem computed : (phase.box xBox).isSome = true := by decide +kernel
theorem bracket : p1.lo < phaseBox.l ∧ phaseBox.h < p1.hi := by decide +kernel
theorem inclusion : allF (fun i : Fin 17 => decide ((wide p1.d i).l ≤ (xBox i).l) &&
    decide ((xBox i).h ≤ (wide p1.d i).h)) = true := by decide +kernel

theorem contained (z : Vec 33) (hz : z ∈ closedBall (Cert.center witness) (dec witness.r)) :
    base 16 z ∈ inBox p1 ∧ phase.real.eval (base 16 z) ∈ Ioo (dec p1.lo) (dec p1.hi) := by
  have h (i : Fin 17) : Holds (xBox i) (base 16 z i) := by
    unfold xBox
    simp only [base,ContinuousLinearMap.pi_apply,ContinuousLinearMap.proj_apply]
    exact wide_ok hz _
  have b : Holds phaseBox (phase.real.eval (base 16 z)) := box_ok h computed
  refine ⟨?_,(div_lt_div_of_pos_right (by exact_mod_cast bracket.1 : (p1.lo:ℝ) < phaseBox.l) dp).trans_le b.1,
    b.2.trans_lt (div_lt_div_of_pos_right (by exact_mod_cast bracket.2 : (phaseBox.h:ℝ) < p1.hi) dp)⟩
  apply mem_closedBall.mpr
  apply (dist_pi_le_iff (estimates good1).1.le).mpr
  intro i
  obtain ⟨a,c⟩ := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true inclusion i)
  have lo : ((wide p1.d i).l:ℝ) ≤ (xBox i).l := by exact_mod_cast of_decide_eq_true a
  have hi : ((xBox i).h:ℝ) ≤ (wide p1.d i).h := by exact_mod_cast of_decide_eq_true c
  have v : Holds (wide p1.d i) (base 16 z i) :=
    ⟨(div_le_div_of_nonneg_right lo dp.le).trans (h i).1,(h i).2.trans (div_le_div_of_nonneg_right hi dp.le)⟩
  simp only [Holds,val,Interval.Has,wide,Int.cast_add,Int.cast_sub,add_div,sub_div] at v
  rw [Real.dist_eq,abs_le]
  unfold Cert.center dec
  constructor <;> linarith

theorem sectionEq (x : Vec 17) (s : ℝ) : sys G x = target 16 s ↔
    (border bratuRow 0 x).1 = 0 ∧ phase.real.eval x = s := by
  constructor
  · intro e
    constructor
    · funext i
      simpa [G,sys,bratu,i.isLt,target,Formula.axis,show i.castSucc ≠ (16 : Fin 17) from Fin.castSucc_ne_last i,border] using
        congrFun e i.castSucc
    · simpa [G,sys,bratu,target,Formula.axis] using congrFun e (Fin.last 16)
  · rintro ⟨a,b⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [G,sys,bratu,target,Formula.axis,b]
    · simpa [G,sys,bratu,j.isLt,target,Formula.axis,show j.castSucc ≠ (16 : Fin 17) from Fin.castSucc_ne_last j,border] using congrFun a j

theorem through :
    ∃ u, Covers G p0 rest u ∧ InjOn u (Icc (dec p0.lo) (finish p0 rest)) ∧
    (∀ s ∈ Icc (dec p0.lo) (finish p0 rest),
      (border bratuRow 0 (u s)).1 = 0 ∧ phase.real.eval (u s) = s) ∧
    ∃ s ∈ Ioo (dec p1.lo) (dec p1.hi), ∃ z : Vec 33,
      z ∈ closedBall (Cert.center witness) (dec witness.r) ∧ sys grid z = 0 ∧
      u s = base 16 z ∧ 3.507498378510761777114583 < u s 16 ∧
      u s 16 < 3.507498378510761777114586 ∧
      TurnAt (border bratuRow 0) (par 16) (u s) (vel 16 z) := by
  obtain ⟨u,a⟩ := stitch accepted
  obtain ⟨z,⟨hz,hg,lo,hi,_,tr⟩,_⟩ := fullFold
  obtain ⟨box,hs⟩ := contained z hz
  have middle := (a.parts p1 (by simp [rest])).1
  have eq := (middle.2 _ (Ioo_subset_Icc_self hs)).2.2 _ box ((sectionEq _ _).mpr ⟨tr.1,rfl⟩)
  refine ⟨u,a,a.inj,fun s h => (sectionEq _ _).mp (a.root s h),_,hs,z,hz,hg,eq.symm,?_⟩
  rw [← eq]
  have e : base 16 z 16 = z 32 := basep (n := 16) z
  rw [e]
  exact ⟨lo,hi,tr⟩
end
end LeanCAP.PAL.BratuData
