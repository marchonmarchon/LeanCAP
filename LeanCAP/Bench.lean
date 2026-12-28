import LeanCAP.Auto
namespace LeanCAP.Scale
open Sparse Code Cert
def diffusive {m : ℕ} (u : Fin m → Code (m+1)) (i : Fin m) : Code (m+1) :=
  let a := if h : 0 < i.val then u ⟨i.val-1,by omega⟩ else const 0
  let b := if h : i.val+1 < m then u ⟨i.val+1,h⟩ else const 0
  plus (times (const 2) (u i)) (times (const (-1)) (plus a b))
def bratu (n : ℕ) : Model n := fun i =>
  plus (times (const ((n+1:ℤ)^2)) (diffusive (fun j => var j.castSucc) i))
    (times (const (-1)) (times (var (Fin.last n)) (exponential (var i.castSucc))))
namespace B32
def model := bratu 32
def grid := augment model 0
end B32
end LeanCAP.Scale
