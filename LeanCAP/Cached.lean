import LeanCAP.Dot
open LeanCAP.Fixed
namespace LeanCAP.Cert
variable {n : ℕ}
def tableOK (F : Sys n) (d : Data n) (r : Fin n → Box) (J : Fin n → Fin n → Box) :=
  allF fun k => decide ((F k).box (middle d) = some (r k)) &&
    allF fun j => decide (jac (F k) d j = some (J k j))
def fastRow (d : Data n) (r : Fin n → Box) (J : Fin n → Fin n → Box) (i : Fin n) : Bool :=
  4*mag (dot (d.B i) fun k => some (r k)) ≤ d.r &&
    2*(List.ofFn fun j => mag (sub (point (if i = j then 1 else 0))
      (dot (d.B i) fun k => some (J k j)))).sum ≤ D

theorem every {f : Fin n → Bool} (h : ∀ i, f i = true) : allF f = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem cached {F : Sys n} {d : Data n} {r : Fin n → Box} {J : Fin n → Fin n → Box}
    (hr : 0 < d.r) (ok : tableOK F d r J = true) (rows : allF (fastRow d r J) = true) :
    check F d = true := by
  have t (k : Fin n) := (iff_of_eq (Bool.and_eq_true _ _)).mp (all_true ok k)
  have v (k : Fin n) := of_decide_eq_true (t k).1
  have w (k j : Fin n) := of_decide_eq_true (all_true (t k).2 j)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨hr,every fun k => ?_⟩,?_⟩
  · simp only [v,w,Option.isSome_some,Bool.true_and]
    exact every (fun _ => rfl)
  · apply every
    intro i
    simpa only [rowOK,res,defect,v,w,fastRow] using all_true rows i
end LeanCAP.Cert
