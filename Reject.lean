import LeanCAP.Table
import LeanCAP.Grid
import LeanCAP.Witness
open LeanCAP.Cert LeanCAP.Fixed LeanCAP.Sparse
def broken (i : Fin 33) := if i.val = 32 then Code.var 16 else grid i
def wrongSlope (i j : Fin 33) := if i.val = 0 && j.val = 1 then point 0 else slopes i j
def badB : Data 33 := {witness with B := fun _ _ => 0}
#guard !tableOK broken witness values slopes
#guard !tableOK grid witness values wrongSlope
#guard !fastRow badB values slopes 0
#guard !fastRow {witness with r := 1} values slopes 0
#guard check grid witness
