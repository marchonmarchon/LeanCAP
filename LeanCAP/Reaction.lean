import LeanCAP.Bench
namespace LeanCAP.Scale.RD
open Sparse Code Cert

def field (i : Fin 10) : Code 11 := var i.castSucc
def u (i : Fin 5) : Code 11 := field ⟨i.val,by omega⟩
def v (i : Fin 5) : Code 11 := field ⟨i.val+5,by omega⟩

def lap (f : Fin 5 → Code 11) (i : Fin 5) : Code 11 :=
  let a := if h : 0 < i.val then f ⟨i.val-1,by omega⟩ else const 0
  let b := if h : i.val+1 < 5 then f ⟨i.val+1,h⟩ else const 0
  plus (times (const 2) (f i)) (times (const (-1)) (plus a b))

def model : Model 10 := fun k =>
  if h : k.val < 5 then
    let i : Fin 5 := ⟨k.val,h⟩
    plus (plus (lap u i) (times (u i) (v i)))
      (times (const (-1)) (plus (times (u i) (u i)) (var 10)))
  else
    let i : Fin 5 := ⟨k.val-5,by omega⟩
    plus (times (const 2) (plus (lap v i) (v i)))
      (plus (times (v i) (v i)) (times (const (-1)) (u i)))

def grid := augment model 0
end LeanCAP.Scale.RD
