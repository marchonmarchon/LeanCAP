import LeanCAP.CertFold
namespace LeanCAP.Cert
open Sparse Code
variable {n : ℕ}
def dual : Code (n+1) → Code (size n) × Code (size n)
  | const a => (const a,const 0)
  | var i => if h : i.val < n then (var (left ⟨i.val,h⟩),var (right ⟨i.val,h⟩))
    else (var (Fin.last (n+n)), const 0)
  | plus f g => (plus (dual f).1 (dual g).1,plus (dual f).2 (dual g).2)
  | times f g => (times (dual f).1 (dual g).1,
      plus (times (dual f).1 (dual g).2) (times (dual g).1 (dual f).2))
  | exponential f => (exponential (dual f).1,times (exponential (dual f).1) (dual f).2)

theorem dual_ok (f : Code (n+1)) (z : Vec (size n)) :
    (dual f).1.real.eval z = f.real.eval (base n z) ∧
    (dual f).2.real.eval z = (f.real.diff (vel n z)).eval (base n z) := by
  induction f with
  | const a => simp [dual,real,Formula.eval,Formula.diff]
  | var i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [dual,real,Formula.eval,Formula.diff]
    · simp [dual,real,Formula.eval,Formula.diff,j.isLt]
  | plus f g h k | times f g h k => simp [dual,real,Formula.eval,Formula.diff,h,k]
  | exponential f h => simp [dual,real,Formula.eval,Formula.diff,h]

def augment (f : Model n) (k : Fin n) : Sys (size n) := fun i =>
  if h : i.val < n then (dual (f ⟨i.val,h⟩)).1 else
  if g : i.val < n+n then (dual (f ⟨i.val-n,by omega⟩)).2 else plus (var (right k)) (const (-1))

theorem matches_auto (f : Model n) (k : Fin n) : Matches f k (augment f k) := by
  constructor
  · intro z i
    simpa [sys,augment,left,i.isLt] using (dual_ok (f i) z).1
  · intro z i
    simpa [sys,augment,right,show i.val+n < n+n by omega] using (dual_ok (f i) z).2
  · intro z
    simp [sys,augment,real,Formula.eval,sub_eq_add_neg]
end LeanCAP.Cert
