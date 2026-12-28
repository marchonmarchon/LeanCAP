import LeanCAP.Jet
import LeanCAP.Fixed
namespace LeanCAP.Sparse
open Fixed
inductive Code (n : ℕ) where
  | const (k : ℤ)
  | var (i : Fin n)
  | plus (a b : Code n)
  | times (a b : Code n)
  | exponential (a : Code n)
  deriving Repr

namespace Code
variable {n : ℕ}
noncomputable def real : Code n → Formula n
  | const k => .lit k
  | var i => .var i
  | plus a b => .add a.real b.real
  | times a b => .mul a.real b.real
  | exponential a => .exponential a.real

def deps : Code n → List (Fin n)
  | const _ => []
  | var i => [i]
  | plus a b | times a b => a.deps ++ b.deps
  | exponential a => a.deps

def partialAt (i : Fin n) : Code n → Code n
  | const _ => const 0
  | var j => const (if j = i then 1 else 0)
  | plus a b => plus (a.partialAt i) (b.partialAt i)
  | times a b => plus (times a (b.partialAt i)) (times b (a.partialAt i))
  | exponential a => times (exponential a) (a.partialAt i)

def box (B : Fin n → Box) : Code n → Option Box
  | const k => some (point k)
  | var i => some (B i)
  | plus a b => (a.box B).bind fun x => (b.box B).bind fun y => some (add x y)
  | times a b => (a.box B).bind fun x => (b.box B).bind fun y => some (mul x y)
  | exponential a => (a.box B).bind fun t => if safe t then some (Fixed.exp t) else none

theorem sound (f : Code n) {B : Fin n → Box} {x : Formula.Space n}
    (hx : ∀ i, Holds (B i) (x i)) {b : Box} (ok : f.box B = some b) :
    Holds b (f.real.eval x) := by
  induction f generalizing b with
  | const k => simp [box] at ok; subst b; exact pt k
  | var i => simp [box] at ok; subst b; exact hx i
  | plus a c ha hc =>
    simp only [box,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,v,hv,rfl⟩ := ok
    exact (ha hu).add (hc hv)
  | times a c ha hc =>
    simp only [box,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨u,hu,v,hv,rfl⟩ := ok
    exact (ha hu).mul (hc hv)
  | exponential a ha =>
    simp only [box,Option.bind_eq_some_iff] at ok
    obtain ⟨u,hu,h⟩ := ok
    split at h
    · rename_i s; rw [← Option.some.inj h]; exact (ha hu).exp s
    · contradiction

theorem real_partial (f : Code n) (i : Fin n) :
    (f.partialAt i).real = f.real.diff (Formula.axis i) := by
  induction f with
  | const k => simp [real,partialAt,Formula.diff]
  | var j => by_cases h : j = i <;> simp [real,partialAt,Formula.diff,Formula.axis,h]
  | plus a b u v | times a b u v => simp [real,partialAt,Formula.diff,u,v]
  | exponential a u => simp [real,partialAt,Formula.diff,u]

theorem omitted (f : Code n) (i : Fin n) (h : i ∉ f.deps) (x : Formula.Space n) :
    fderiv ℝ f.real.eval x (Formula.axis i) = 0 := by
  rw [← Formula.deriv]
  induction f with
  | const k => rfl
  | var j =>
    have ne : j ≠ i := by intro e; apply h; simp [deps,e]
    simp [real,Formula.diff,Formula.eval,Formula.axis,ne]
  | plus a b u v | times a b u v =>
    simp [deps] at h
    simp [real,Formula.diff,Formula.eval,u h.1,v h.2]
  | exponential a u => simp [real,Formula.diff,Formula.eval,u h]

def support (f : Code n) := f.deps.dedup

def row (f : Code n) (B : Fin n → Box) : List (Fin n × Option Box) :=
  f.support.map fun i => (i,(f.partialAt i).box B)

theorem jacobian (f : Code n) {B : Fin n → Box} {x : Formula.Space n}
    (hx : ∀ i, Holds (B i) (x i)) (i : Fin n) :
    (i ∉ f.support → fderiv ℝ f.real.eval x (Formula.axis i) = 0) ∧
    (∀ b, (i,some b) ∈ f.row B → Holds b (fderiv ℝ f.real.eval x (Formula.axis i))) := by
  constructor
  · intro h; exact f.omitted i (by simpa [support] using h) x
  · intro b hb
    simp [row] at hb
    have t := (f.partialAt i).sound hx hb.2
    rw [real_partial,Formula.deriv] at t
    exact t
end Code

def jacobianRows {n m : ℕ} (F : Fin m → Code n) (B : Fin n → Box) :=
  List.ofFn (fun i => (F i).row B)

end LeanCAP.Sparse
