import LeanCAP.Dot
import LeanCAP.Augmented
import Mathlib.LinearAlgebra.Dimension.Constructions
open Function
noncomputable section
namespace LeanCAP.Cert
variable {n : ℕ}
abbrev size (n : ℕ) := n+n+1
def left (i : Fin n) : Fin (size n) := ⟨i.val,by unfold size; omega⟩
def right (i : Fin n) : Fin (size n) := ⟨i.val+n,by unfold size; omega⟩
def par (n : ℕ) : Vec (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj (Fin.last n)
def base (n : ℕ) : Vec (size n) →L[ℝ] Vec (n+1) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
    (if h : i.val < n then left ⟨i.val,h⟩ else Fin.last (n+n))
def vel (n : ℕ) : Vec (size n) →L[ℝ] Vec (n+1) :=
  ContinuousLinearMap.pi fun i => if h : i.val < n then
    ContinuousLinearMap.proj (right ⟨i.val,h⟩) else 0
def unpack (n : ℕ) : Vec (size n) →L[ℝ] Vec n × Vec n × ℝ :=
  (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (left i)).prod
    ((ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (right i)).prod
      (ContinuousLinearMap.proj (Fin.last (n+n))))
@[simp] theorem basel (z : Vec (size n)) (i : Fin n) : base n z i.castSucc = z (left i) := by
  simp [base,i.isLt]
@[simp] theorem vell (z : Vec (size n)) (i : Fin n) : vel n z i.castSucc = z (right i) := by
  simp [vel,i.isLt]
@[simp] theorem basep (z : Vec (size n)) : base n z (Fin.last n) = z (Fin.last (n+n)) := by
  simp [base]
@[simp] theorem velp (z : Vec (size n)) : vel n z (Fin.last n) = 0 := by simp [vel]

theorem bij (n : ℕ) : Bijective (unpack n) := by
  have h : Injective (unpack n) := by
    intro x y e
    funext i
    by_cases a : i.val < n
    · exact congrFun (congrArg Prod.fst e) ⟨i.val,a⟩
    by_cases b : i.val < n+n
    · let j : Fin n := ⟨i.val-n,by omega⟩
      have t : i = right j := Fin.ext (by simp [right,j]; omega)
      rw [t]
      exact congrFun (congrArg Prod.fst (congrArg Prod.snd e)) j
    · have t : i = Fin.last (n+n) := Fin.ext (by simp [size] at *; omega)
      rw [t]
      exact congrArg Prod.snd (congrArg Prod.snd e)
  refine ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (unpack n).toLinearMap) ?_).mp h⟩
  simp [Vec,size,Module.finrank_prod,add_assoc]

theorem pack_lift (a b : Vec (n+1)) (hb : par n b = 0) :
    ∃ z, base n z = a ∧ vel n z = b := by
  obtain ⟨z,hz⟩ := (bij n).2 (fun i => a i.castSucc,fun i => b i.castSucc,a (Fin.last n))
  refine ⟨z,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [basep]; exact congrArg Prod.snd (congrArg Prod.snd hz)
    · rw [basel]; exact congrFun (congrArg Prod.fst hz) j
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [velp]; exact hb.symm
    · rw [vell]; exact congrFun (congrArg Prod.fst (congrArg Prod.snd hz)) j
end LeanCAP.Cert
