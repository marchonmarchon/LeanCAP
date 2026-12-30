"""Exact normal-form branches and transverse variational solutions."""

from pathlib import Path
from nonlinear190 import q, lit, require


def branch(d):
    require(
        set(d) == {"schema", "b", "offset", "exp", "saturation", "shear", "omega"},
        "branch input",
    )
    b, e, k, h, c, w = [
        q(d[j]) for j in ("b", "offset", "exp", "saturation", "shear", "omega")
    ]
    require(
        w > 0 and h >= 0 and e >= 0 and b / 2 + e > 0,
        "positive radius and frequency, nonnegative offset and saturation required",
    )
    a = e * e - b * b / 4
    src = Path(__file__).with_name("Branch.lean").read_text()
    rows = []
    for i, s in enumerate(sorted({b / 2 + e, b / 2 - e})):
        if s <= 0:
            continue
        A, B, K, H, C, W, S = map(lit, (a, b, k, h, c, w, s))
        op = "<" if 2 * s > b else ">" if 2 * s < b else "="
        status = {"<": "attracting", ">": "repelling", "=": "neutral"}[op]
        src += f"""
theorem response{i} :
    (∃ X Y : ℝ → ℝ, X 0 ≠ X (π/{W}) ∧ Function.Periodic X (2*π/{W}) ∧
      Function.Periodic Y (2*π/{W}) ∧ ∀ t, radius {C} (X t) (Y t)={S} ∧
      HasDerivAt X (U {A} {B} {K} {H} {C} {W} (X t) (Y t)) t ∧
      HasDerivAt Y (V {A} {B} {K} {H} {C} {W} (X t) (Y t)) t) ∧
    HasDerivAt (drift {A} {B} {K} {H}) (rate {B} {K} {H} {S}) {S} ∧
    (∃ R : ℝ → ℝ, R 0=1 ∧ (∀ t, HasDerivAt R (rate {B} {K} {H} {S}*R t) t) ∧
      R (2*π/{W})=exp (rate {B} {K} {H} {S}*(2*π/{W}))) ∧
    exp (rate {B} {K} {H} {S}*(2*π/{W})) {op} 1 := by
  have hz : amp {A} {B} {S}=0 := by norm_num [amp]
  have r := transverse {A} {B} {K} {H} {S} (2*π/{W}) (by norm_num) (by norm_num) hz
  refine ⟨orbit _ _ _ _ _ _ _ (by norm_num) (by norm_num) hz,r.1,r.2,?_⟩
"""
        if op == "=":
            src += "  norm_num [rate]\n"
        else:
            src += f"  have g : 0 < 2*{S}*gain {K} {H} {S}*(2*π/{W}) := by unfold gain; positivity\n"
            src += (
                "  apply "
                + ("Real.exp_lt_one_iff" if op == "<" else "Real.one_lt_exp_iff")
                + ".mpr\n  unfold rate; linarith only [g]\n"
            )
        rows.append(
            dict(
                radius_squared=str(s),
                stability=status,
                exponent_factor=str(2 * s * (b - 2 * s) / (1 + h * s)),
                exp_argument=str(-k * s),
            )
        )
    return src + "end GlobalCheck\n", dict(
        scope="Sheared periodic branches and transverse scalar Floquet solutions",
        a=str(a),
        period_pi=str(2 / w),
        cycles=rows,
    )


def ricker(d):
    require(set(d) == {"schema", "ratio"}, "Ricker input")
    r = q(d["ratio"])
    require(r > 1, "distinct positive points require ratio above one")
    x = 2 / (1 + r)
    y = x * r
    a = (r + 1) / (r - 1)
    R, X, Y, A = map(lit, (r, x, y, a))
    src = f"""import LeanCAP.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
noncomputable section
namespace GlobalCheck
open Real
def parameter := {A}*log {R}
def f (x : ℝ) := x*exp (parameter*(1-x))
def df (x : ℝ) := exp (parameter*(1-x))*(1-parameter*x)
theorem diff (x : ℝ) : HasDerivAt f (df x) x := by
  unfold f df
  convert ((hasDerivAt_id' x).mul ((((hasDerivAt_id' x).const_sub 1).const_mul parameter).exp)) using 1 <;>
    (try funext w) <;> simp <;> ring
theorem result : f {X}={Y} ∧ f {Y}={X} ∧ {X}≠{Y} ∧
    HasDerivAt (f ∘ f) ((1-parameter*{Y})*(1-parameter*{X})) {X} := by
  have hp : exp (parameter*(1-{X})) = {R} := by
    rw [show parameter*(1-{X}) = log {R} by unfold parameter; ring, exp_log (by norm_num)]
  have hn : exp (parameter*(1-{Y})) = {R}⁻¹ := by
    rw [show parameter*(1-{Y}) = -log {R} by unfold parameter; ring, exp_neg, exp_log (by norm_num)]
  have h : f {X}={Y} := by unfold f; rw [hp]; norm_num
  refine ⟨h,?_,by norm_num,?_⟩
  · unfold f; rw [hn]; norm_num
  · have der := (diff (f {X})).comp {X} (diff {X})
    rw [h] at der
    unfold df at der
    rw [hp,hn] at der
    convert der using 1 <;> ring
end GlobalCheck
"""
    return src, dict(
        scope="Ricker map minimal two-cycle and return derivative",
        points=[str(x), str(y)],
        parameter=f"{a} * log({r})",
        multiplier=f"(1-p*{x})*(1-p*{y})",
    )


def cusp(d):
    require(
        set(d) == {"schema", "roots"}
        and type(d["roots"]) is list
        and len(d["roots"]) == 3,
        "three cusp roots",
    )
    roots = sorted(map(q, d["roots"]))
    x, y, z = roots
    require(x + y + z == 0, "depressed cubic requires zero root sum")
    a = x * y * z
    b = -x * y - x * z - y * z
    X, Y, Z, A, B = map(lit, (x, y, z, a, b))
    src = f"""import LeanCAP.Dynamics
import Mathlib.Tactic
namespace GlobalCheck
noncomputable section
def f (a b x : ℝ) := a+b*x-x^3
def disc (a b : ℝ) := 4*b^3-27*a^2
theorem fold (a b t : ℝ) :
    f a b t=0 ∧ b-3*t^2=0 ↔ a= -2*t^3 ∧ b=3*t^2 := by
  unfold f
  constructor
  · rintro ⟨h,g⟩
    have e : b=3*t^2 := sub_eq_zero.mp g
    rw [e] at h
    exact ⟨by linarith,e⟩
  · rintro ⟨rfl,rfl⟩; constructor <;> ring
theorem cusp (t : ℝ) : disc (-2*t^3) (3*t^2)=0 ∧
    ∀ x, f (-2*t^3) (3*t^2) x= -(x-t)^2*(x+2*t) := by
  unfold disc f; constructor
  · ring
  · intro x; ring
theorem result (x : ℝ) : (f {A} {B} x=0 ↔ x={X} ∨ x={Y} ∨ x={Z}) ∧
    HasDerivAt (f {A} {B}) ({B}-3*x^2) x := by
  constructor
  · rw [show f {A} {B} x= -((x-{X})*((x-{Y})*(x-{Z}))) by unfold f; ring]
    simp only [neg_eq_zero,mul_eq_zero,sub_eq_zero]
  · unfold f
    convert ((((hasDerivAt_id' x).const_mul {B}).const_add {A}).sub
      ((hasDerivAt_id' x).pow 3)) using 1 <;> (try funext w) <;> simp <;> ring
end
end GlobalCheck
"""
    return src, dict(
        scope="Cubic cusp fold locus and complete equilibrium set",
        a=str(a),
        b=str(b),
        roots=list(map(str, sorted(set(roots)))),
        slopes=[str(b - 3 * t * t) for t in sorted(set(roots))],
    )
