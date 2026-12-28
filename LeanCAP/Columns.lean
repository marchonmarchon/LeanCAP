import LeanCAP.Cached
namespace LeanCAP.Scale
open Fixed Cert
variable {n : ℕ}
def emptyCell (x : Box) := x.l == 0 && x.h == 0
def stored (j : Fin n → Box) := (List.finRange n).filter (fun k => !emptyCell (j k))
def compressed (j : Fin n → Box) (b : Fin n → ℤ) (ks : List (Fin n)) :=
  ks.foldr (fun k a => add (mul (exactD (b k)) (j k)) a) (point 0)

theorem compress_eq (j : Fin n → Box) (b : Fin n → ℤ) :
    compressed j b (stored j) = dot b (fun k => some (j k)) := by
  unfold compressed stored dot sumB
  rw [List.ofFn_eq_map,List.foldr_map]
  induction List.finRange n with
  | nil => rfl
  | cons k ks ih =>
    rw [List.filter_cons,List.foldr_cons]
    unfold emptyCell at *
    cases e : ((j k).l == 0 && (j k).h == 0) <;>
      simp only [Option.getD_some,e,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.foldr_cons,ih]
    all_goals first | rfl | (symm; exact (show ∀ x : Box, add (point 0) x = x from fun x => by simp [add,point]) _)

abbrev Cols (n : ℕ) := Fin n → List (Fin n)
def colOK (J : Fin n → Fin n → Box) (L : Cols n) :=
  allF (fun j => decide (L j = stored fun i => J i j))
def sparseRow (d : Data n) (r : Fin n → Box) (J : Fin n → Fin n → Box) (L : Cols n)
    (i : Fin n) : Bool :=
  4*mag (dot (d.B i) fun k => some (r k)) ≤ d.r &&
    2*(List.ofFn fun j => mag (sub (point (if i = j then 1 else 0))
      (compressed (fun k => J k j) (d.B i) (L j)))).sum ≤ D

theorem sparseCheck {F : Sys n} {d : Data n} {r : Fin n → Box} {J : Fin n → Fin n → Box}
    {L : Cols n} (hr : 0 < d.r) (ok : tableOK F d r J = true) (col : colOK J L = true)
    (rows : allF (sparseRow d r J L) = true) : check F d = true := by
  have e (j) : L j = stored (fun i => J i j) := of_decide_eq_true (all_true col j)
  apply cached hr ok
  apply every
  intro i
  simpa only [sparseRow,fastRow,e,compress_eq] using all_true rows i
end LeanCAP.Scale
