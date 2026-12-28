import LeanCAP.Sparse
namespace LeanCAP.Sparse
open Code Fixed
def bratuRow (i : Fin 16) : Code 17 :=
  let u := var i.castSucc
  let l := if h : i.val > 0 then var (n := 17) ⟨i.val-1, by omega⟩ else const 0
  let r := if h : i.val < 15 then var (n := 17) ⟨i.val+1, by omega⟩ else const 0
  plus (times (const 289) (plus (times (const 2) u) (times (const (-1)) (plus l r))))
    (times (const (-1)) (times (var 16) (exponential u)))

def pattern16 := List.ofFn (fun i => (bratuRow i).support)
theorem entries : pattern16.flatten.length = 62 ∧
    (pattern16.flatten.filter (fun j => j.val < 16)).length = 46 := by decide +kernel
def smoke (k : ℤ) :=
  (jacobianRows bratuRow (fun j => point (if j.val = 16 then 4 else k))).flatten.all
    (fun e => e.2.isSome)
theorem rejected : smoke 3 = false := by decide +kernel
end LeanCAP.Sparse
