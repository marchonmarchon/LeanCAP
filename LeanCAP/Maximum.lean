import LeanCAP.BratuModel
import LeanCAP.FullFold
namespace LeanCAP.PAL
open Cert Sparse Fixed Real Metric
noncomputable section
abbrev X := Vec 16
def prev (x : X) (i : Fin 16) := if h : i.val > 0 then x ⟨i.val-1,by omega⟩ else 0
def next (x : X) (i : Fin 16) := if h : i.val < 15 then x ⟨i.val+1,by omega⟩ else 0
def lap (x : X) (i : Fin 16) := 289*(2*x i-(prev x i + next x i))
def state (x : Vec 17) : X := fun i => x i.castSucc
def sol (x : Vec 17) := ∀ i, lap (state x) i = x 16 * exp (state x i)

theorem cross (x y : X) : ∑ i, x i * prev y i = ∑ i, y i * next x i := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i => y i * next x i)]
  simp only [show prev y 0 = 0 by simp [prev], show next x (Fin.last 15) = 0 by simp [next],
    mul_zero,zero_add,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [prev,next,i.isLt]
  exact mul_comm _ _

theorem green (x y : X) : ∑ i, x i * lap y i = ∑ i, y i * lap x i := by
  simp only [lap,mul_sub,mul_add,← mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have a (u v : X) : ∑ i, u i*289*prev v i = ∑ i, v i*289*next u i := by
    simpa only [Finset.mul_sum,mul_left_comm (289:ℝ),← mul_assoc] using
      congrArg (fun t : ℝ => 289*t) (cross u v)
  rw [a x y,a y x,add_comm (∑ i, y i*289*next x i)]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem sol_iff (x : Vec 17) : (border bratuRow 0 x).1 = 0 ↔ sol x := by
  rw [funext_iff]
  unfold sol
  apply forall_congr'
  intro i
  simp only [border,bratuRow,lap,state,prev,next]
  split_ifs <;> simp [Code.real,Formula.eval] <;> constructor <;> intro h <;> linarith

def nv (z : Vec 33) : X := fun i => z (right i)
theorem null_eq (z : Vec 33) (h : sys grid z = 0) (i : Fin 16) :
    lap (nv z) i = (base 16 z) 16 * exp (state (base 16 z) i) * nv z i := by
  have q : grid (right i) = null16 i := by simp [grid,right,show i.val+16 < 32 by omega]
  have a := congrFun h (right i)
  simp only [sys,q,null16,stencil16,Pi.zero_apply] at a
  rw [show (base 16 z) 16 = z 32 from basep (n := 16) z]
  simp only [state,basel,lap,nv,prev,next]
  split_ifs at * <;> simp [Code.real,Formula.eval,left,right] at * <;> linarith

theorem positive (z : Vec 33) (h : z ∈ closedBall (center witness) (dec witness.r)) (i : Fin 16) :
    0 < nv z i := by
  have p : allF (fun k : Fin 16 => decide (0 < (wide witness (right k)).l)) = true := by decide +kernel
  have l := of_decide_eq_true (all_true p i)
  exact lt_of_lt_of_le (div_pos (by exact_mod_cast l) dp) (wide_ok h (right i)).1
end
end LeanCAP.PAL
