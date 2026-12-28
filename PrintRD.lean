import LeanCAP.RDData
open LeanCAP.Cert LeanCAP.Fixed LeanCAP.Scale.RD
def showCell (a : Option Box) : String :=
  match a with
  | some b => s!"⟨{b.l},{b.h}⟩"
  | none => "ERROR"
def main : IO Unit := do
  for i in List.finRange 21 do
    IO.println s!"{i.val} -1 {showCell ((grid i).box (middle data))}"
    for j in List.finRange 21 do
      if j ∈ (grid i).deps then
        IO.println s!"{i.val} {j.val} {showCell (jac (grid i) data j)}"
