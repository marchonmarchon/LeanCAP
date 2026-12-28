import LeanCAP.CheckSystem
namespace LeanCAP.Cert
open Sparse Code
def stencil16 (i : Fin 16) (shift : ℕ) (hs : shift ≤ 16) : Code 33 :=
  let u := var (n := 33) ⟨i.val+shift, by omega⟩
  let l := if h : i.val > 0 then var (n := 33) ⟨i.val-1+shift, by omega⟩ else const 0
  let r := if h : i.val < 15 then var (n := 33) ⟨i.val+1+shift, by omega⟩ else const 0
  times (const 289) (plus (times (const 2) u) (times (const (-1)) (plus l r)))
def eq16 (i : Fin 16) : Code 33 :=
  plus (stencil16 i 0 (by decide)) (times (const (-1))
    (times (var 32) (exponential (var ⟨i.val,by omega⟩))))
def null16 (i : Fin 16) : Code 33 :=
  plus (stencil16 i 16 (by decide)) (times (const (-1))
    (times (times (var 32) (exponential (var ⟨i.val,by omega⟩))) (var ⟨i.val+16,by omega⟩)))
def grid : Sys 33 := fun i =>
  if h : i.val < 16 then eq16 ⟨i.val,h⟩ else
  if g : i.val < 32 then null16 ⟨i.val-16,by omega⟩ else plus (var 16) (const (-1))
end LeanCAP.Cert
