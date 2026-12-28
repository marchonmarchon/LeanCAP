import LeanCAP.B32Table
import LeanCAP.RDTable
import LeanCAP.Columns
open LeanCAP LeanCAP.Cert LeanCAP.Fixed LeanCAP.Scale
namespace Tests09
def missing (j : Fin 65) := if j.val = 0 then (B32.cols j).drop 1 else B32.cols j
def duplicate (j : Fin 21) := if j.val = 0 then (0 : Fin 21) :: RD.cols j else RD.cols j
def badSlope (i j : Fin 21) := if i.val = 0 && j.val = 0 then point 0 else RD.J i j
def noInverse : Data 65 := {B32.data with B := fun _ _ => 0}
#guard !(colOK B32.J missing)
#guard !(colOK RD.J duplicate)
#guard !(tableOK RD.grid RD.data RD.vals badSlope)
#guard !(sparseRow noInverse B32.vals B32.J B32.cols 0)
#guard !(sparseRow {RD.data with r := 1} RD.vals RD.J RD.cols 0)
end Tests09
