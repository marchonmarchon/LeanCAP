import LeanCAP.Sparse
namespace LeanCAP.Cert
open Fixed Sparse
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Sys (n : ℕ) := Fin n → Code n
structure Data (n : ℕ) where
  c : Fin n → ℤ
  B : Fin n → Fin n → ℤ
  r : ℤ
variable {n : ℕ}
def allF (f : Fin n → Bool) := (List.ofFn f).all id
def sumB (f : Fin n → Box) : Box :=
  (List.ofFn f).foldr add (point 0)
def mag (b : Box) := max (-b.l) b.h
def exactD (a : ℤ) : Box := ⟨a,a⟩
def middle (d : Data n) (i : Fin n) := exactD (d.c i)
def wide (d : Data n) (i : Fin n) : Box := ⟨d.c i-d.r,d.c i+d.r⟩
def jac (f : Code n) (d : Data n) (j : Fin n) : Option Box :=
  if j ∈ f.deps then (f.partialAt j).box (wide d) else some (point 0)
def valid (F : Sys n) (d : Data n) :=
  allF fun k => ((F k).box (middle d)).isSome && allF (fun j => (jac (F k) d j).isSome)
def dot (b : Fin n → ℤ) (x : Fin n → Option Box) : Box :=
  sumB fun k =>
    let t := (x k).getD (point 0)
    if t.l == 0 && t.h == 0 then point 0 else mul (exactD (b k)) t
def res (F : Sys n) (d : Data n) (i : Fin n) :=
  dot (d.B i) fun k => (F k).box (middle d)
def defect (F : Sys n) (d : Data n) (i j : Fin n) :=
  sub (point (if i = j then 1 else 0)) (dot (d.B i) fun k => jac (F k) d j)
def rowOK (F : Sys n) (d : Data n) (i : Fin n) : Bool :=
  4*mag (res F d i) ≤ d.r &&
    2*(List.ofFn fun j => mag (defect F d i j)).sum ≤ D
def check (F : Sys n) (d : Data n) := decide (0 < d.r) && valid F d && allF (rowOK F d)
end LeanCAP.Cert
