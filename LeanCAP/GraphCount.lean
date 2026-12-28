import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree
import LeanCAP.Atlas

namespace LeanCAP.GraphCount
open Cert
variable {n : ℕ}

/-- A normalized geometric turn is critical for every differentiable
solution parametrization through it, regardless of the chosen pivot. -/
theorem critical_of_turn {f : Model n} {k : Fin n} {u : ℝ → Vec (n+1)}
    {t : ℝ} {v w : Vec (n+1)}
    (du : HasDerivAt u w t)
    (sol : ∀ s, (border f k (u s)).1 = 0)
    (turn : TurnAt (border f k) (par n) (u t) v) :
    deriv (fun s => u s (Fin.last n)) t = 0 := by
  have d := (((Cert.smooth f k).differentiable (by norm_num)) (u t)).hasFDerivAt
  have pair := d.comp_hasDerivAt t du
  have hk := (hasDerivAt_pi.mp du) k.castSucc
  have eq : border f k ∘ u = fun s => ((0 : Vec n),u s k.castSucc) := by
    funext s
    exact Prod.ext (sol s) rfl
  rw [eq] at pair
  have e := pair.unique ((hasDerivAt_const t (0 : Vec n)).prodMk hk)
  have velEq : w = w k.castSucc • v := by
    apply turn.2.2.2.1.1
    rw [e,map_smul,turn.2.2.1]
    simp
  rw [((hasDerivAt_pi.mp du) (Fin.last n)).deriv]
  change par n w = 0
  rw [velEq,map_smul,turn.2.1,smul_zero]

/-- A degree bound turns distinct certified roots into a closed list. -/
theorem exhaust (q : Polynomial ℝ) (g : ℝ → ℝ) (S : Finset ℝ)
    (ev : ∀ t, q.eval t = g t) (ne : ∃ t, g t ≠ 0)
    (deg : q.natDegree ≤ S.card) (zeros : ∀ t ∈ S, g t = 0) :
    ∀ t, g t = 0 ↔ t ∈ S := by
  have nz : q ≠ 0 := by
    obtain ⟨t,h⟩ := ne
    intro eq
    exact h (by rw [← ev,eq,Polynomial.eval_zero])
  have e := Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    (p := q) (S := S) (fun t ht => (ev t).trans (zeros t ht)) deg nz
  intro t
  rw [← ev,← Polynomial.IsRoot.def,← Polynomial.mem_roots nz,e,Finset.mem_val]

end LeanCAP.GraphCount
