import LeanCAP.CertFold
import LeanCAP.Grid
import LeanCAP.SparseTest
namespace LeanCAP.Cert
open Sparse Code Formula
theorem grid_matches : Matches bratuRow 0 grid := by
  have p (i : Fin 16) : grid (left i) = eq16 i := by simp [grid,left,i.isLt]
  have q (i : Fin 16) : grid (right i) = null16 i := by
    simp [grid,right,show i.val+16 < 32 by omega]
  constructor
  · intro z i
    unfold sys
    rw [p]
    simp only [eq16,bratuRow,stencil16]
    split_ifs <;> simp (disch := omega) [real,eval,base,left,i.isLt] <;> (first | omega | rfl | (split_ifs <;> first | omega | rfl))
  · intro z i
    unfold sys
    rw [q]
    simp only [null16,bratuRow,stencil16]
    split_ifs <;> simp (disch := omega) [real,eval,diff,base,vel,left,right,i.isLt,mul_assoc] <;> (first | omega | rfl | (split_ifs <;> first | omega | rfl))
  · intro z
    simp [sys,grid,right,real,eval,sub_eq_add_neg]
    rfl
end LeanCAP.Cert
