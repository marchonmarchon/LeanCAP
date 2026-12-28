import LeanCAP.Section
import LeanCAP.SparseTest
namespace LeanCAP.PAL
open Cert Sparse Code
def cubic : Sys 2 := fun i =>
  let x := var (n := 2) 0
  let y := var (n := 2) 1
  if i.val = 0 then plus (plus (times (const 16) y) (times (const (-1)) x)) (times x (times x x))
    else plus (times (const 16) x) y

def bratu (phase : Code 17) : Sys 17 := fun i =>
  if h : i.val < 16 then bratuRow ⟨i.val,h⟩ else phase
end LeanCAP.PAL
