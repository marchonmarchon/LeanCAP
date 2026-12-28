import LeanCAP.Witness
import LeanCAP.Grid
open LeanCAP.Cert LeanCAP.Fixed
def showBox (a : Option Box) : String :=
  match a with
  | some b => s!"⟨{b.l},{b.h}⟩"
  | none => "ERROR"
def main : IO Unit := do
  for i in List.finRange 33 do
    IO.println s!"{i.val} -1 {showBox ((grid i).box (middle witness))}"
    for j in List.finRange 33 do
      if j ∈ (grid i).deps then
        IO.println s!"{i.val} {j.val} {showBox (jac (grid i) witness j)}"
