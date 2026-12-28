import LeanCAP.B32Table
import LeanCAP.RDTable
import LeanCAP.Table
import LeanCAP.Witness
import LeanCAP.Columns
open LeanCAP LeanCAP.Cert LeanCAP.Fixed LeanCAP.Scale

def timeRows (label : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoNanosNow
  unless f () do throw (IO.userError label)
  let e ← IO.monoNanosNow
  IO.println s!"{label} {e - t} ns"

def runRows {n : ℕ} (name : String) (d : Data n) (v : Fin n → Box)
    (J : Fin n → Fin n → Box) (cols : Cols n) : IO Unit := do
  unless colOK J cols do throw (IO.userError "bad support")
  let dense := fun (_ : Unit) => allF (fastRow d v J)
  let sparse := fun (_ : Unit) => allF (sparseRow d v J cols)
  for _ in [:2] do
    timeRows (name ++ " dense") dense
    timeRows (name ++ " sparse") sparse
    timeRows (name ++ " sparse") sparse
    timeRows (name ++ " dense") dense

def main : IO Unit := do
  let a := (List.ofFn (fun j : Fin 33 => stored (fun i => slopes i j)))
  runRows "B16" witness values slopes (fun i => a[i.val]?.getD [])
  runRows "RD" RD.data RD.vals RD.J RD.cols
  runRows "B32" B32.data B32.vals B32.J B32.cols
