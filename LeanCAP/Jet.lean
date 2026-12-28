import LeanCAP.Interval
import LeanCAP.Banach
noncomputable section
namespace LeanCAP
inductive Formula (n : ℕ) where
  | lit (a : ℝ)
  | var (i : Fin n)
  | add (f g : Formula n)
  | mul (f g : Formula n)
  | exponential (f : Formula n)

namespace Formula
variable {n : ℕ}
abbrev Space (n : ℕ) := Fin n → ℝ

def eval : Formula n → Space n → ℝ
  | lit a => fun _ => a
  | var i => fun x => x i
  | add f g => fun x => f.eval x + g.eval x
  | mul f g => fun x => f.eval x * g.eval x
  | exponential f => fun x => Real.exp (f.eval x)

def enclose : Formula n → (Fin n → Interval) → Interval
  | lit a => fun _ => Interval.point a
  | var i => fun b => b i
  | add f g => fun b => (f.enclose b).plus (g.enclose b)
  | mul f g => fun b => (f.enclose b).times (g.enclose b)
  | exponential f => fun b => (f.enclose b).exponential

def diff (v : Space n) : Formula n → Formula n
  | lit _ => lit 0
  | var i => lit (v i)
  | add f g => add (f.diff v) (g.diff v)
  | mul f g => add (mul f (g.diff v)) (mul g (f.diff v))
  | exponential f => mul (exponential f) (f.diff v)

theorem encloses (f : Formula n) {x : Space n} {b : Fin n → Interval}
    (h : ∀ i, (b i).Has (x i)) : (f.enclose b).Has (f.eval x) := by
  induction f with
  | lit a => exact Interval.exactPoint a
  | var i => exact h i
  | add _ _ a b => exact a.plus b
  | mul _ _ a b => exact a.times b
  | exponential _ a => exact a.exponential

theorem smooth (f : Formula n) : ContDiff ℝ 2 f.eval := by
  induction f with
  | lit a => exact contDiff_const
  | var i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | exponential _ a => exact a.exp

theorem deriv (f : Formula n) (x v : Space n) :
    (f.diff v).eval x = fderiv ℝ f.eval x v := by
  have D (g : Formula n) := (g.smooth.differentiable (by norm_num) x).hasFDerivAt
  induction f with
  | lit a => simp [diff,eval]
  | var i =>
    let p : Space n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change v i = fderiv ℝ p x v
    rw [p.hasFDerivAt.fderiv]; rfl
  | add f g a b =>
    change _ = fderiv ℝ (f.eval + g.eval) x v
    rw [((D f).add (D g)).fderiv]
    simp [diff,eval,a,b]
  | mul f g a b =>
    change _ = fderiv ℝ (f.eval * g.eval) x v
    rw [((D f).mul (D g)).fderiv]
    simp [diff,eval,a,b]
  | exponential f a =>
    change _ = fderiv ℝ (fun z => Real.exp (f.eval z)) x v
    rw [(D f).exp.fderiv]
    simp [diff,eval,a]

theorem second (f : Formula n) (x v w : Space n) :
    ((f.diff w).diff v).eval x = fderiv ℝ (fderiv ℝ f.eval) x v w := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f.eval) := f.smooth.fderiv_right (by norm_num)
  have h := ((hd.differentiable (by norm_num)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const w x (𝕜 := ℝ))
  have e : (f.diff w).eval = fun y => fderiv ℝ f.eval y w := funext fun y => f.deriv y w
  rw [deriv,e,h.fderiv]
  simp

theorem jet (f : Formula n) {x : Space n} {b : Fin n → Interval}
    (h : ∀ i, (b i).Has (x i)) (v w : Space n) :
    (f.enclose b).Has (f.eval x) ∧
    ((f.diff v).enclose b).Has (fderiv ℝ f.eval x v) ∧
    (((f.diff w).diff v).enclose b).Has (fderiv ℝ (fderiv ℝ f.eval) x v w) := by
  rw [← f.deriv,← f.second]
  exact ⟨f.encloses h,(f.diff v).encloses h,((f.diff w).diff v).encloses h⟩

def axis (i : Fin n) : Space n := fun j => if j = i then 1 else 0

theorem system {m : ℕ} (F : Fin m → Formula n) {x : Space n} {b : Fin n → Interval}
    (h : ∀ i, (b i).Has (x i)) (k : Fin m) (i j : Fin n) :
    (((F k).diff (axis i)).enclose b).Has (fderiv ℝ (F k).eval x (axis i)) ∧
    ((((F k).diff (axis j)).diff (axis i)).enclose b).Has
      (fderiv ℝ (fderiv ℝ (F k).eval) x (axis i) (axis j)) :=
  ((F k).jet h (axis i) (axis j)).2
end Formula
end LeanCAP
