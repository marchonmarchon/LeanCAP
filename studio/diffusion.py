"""Two-component linear reaction–diffusion mode certificates."""

import json
from spectrum import parse, field_proof, evaluate
from nonlinear190 import q, require, lit


def generate(d):
    require(
        set(d) == {"schema", "field", "point", "diffusion", "modes"}
        and len(d["point"]) == 2,
        "two states required",
    )
    p, _, rows = parse(
        json.dumps(
            dict(schema="leancap.spectrum/1", field=d["field"], point=d["point"])
        )
    )
    require(
        all(row and evaluate(row, p) == 0 for row in rows),
        "supply an exact equilibrium and nonempty rows",
    )
    J = [[evaluate(row, p, i) for i in range(2)] for row in rows]
    (a, b), (c, e) = J
    u, v = map(q, d["diffusion"])
    s = -(a + e)
    t = a * e - b * c
    require(
        min(u, v, s, t) > 0,
        "need positive diffusivities and strictly stable uniform kinetics",
    )
    m = a * v + e * u
    modes = list(map(q, d["modes"]))
    require(
        1 <= len(modes) <= 64 and min(modes) >= 0,
        "supply 1–64 nonnegative eigenvalues of the negative Laplacian",
    )
    lines = field_proof(p, rows, J)
    lines += [
        f"""def mode (k : ℝ) := det2 ({lit(a)}-{lit(u)}*k) {lit(b)} {lit(c)} ({lit(e)}-{lit(v)}*k)
def slope (k : ℝ) := {lit(s)} + {lit(u + v)}*k
def D (k : ℝ) := {lit(t)} - {lit(m)}*k + {lit(u * v)}*k^2
theorem characteristic (k : ℝ) : mode k = quad (slope k) (D k) := by
  funext z; unfold mode det2 quad slope D; push_cast; ring
theorem criterion (k : ℝ) (hk : 0 ≤ k) : Quiet (mode k) ↔ 0 ≤ D k := by
  rw [characteristic, quadratic]
  exact and_iff_right (by unfold slope; linarith)
theorem uniformStable : Stable (mode 0) := by
  rw [characteristic]; apply quadraticStrict <;> norm_num [slope,D]
"""
    ]
    results = []
    for i, k in enumerate(modes):
        det = t - m * k + u * v * k * k
        claim = "Stable" if det > 0 else "Growing" if det < 0 else "Quiet"
        proof = {
            "Stable": "rw [characteristic]; apply quadraticStrict <;> norm_num [slope,D]",
            "Growing": "apply growth; rw [criterion _ (by norm_num)]; norm_num [D]",
            "Quiet": "rw [criterion _ (by norm_num)]; norm_num [D]",
        }[claim]
        lines.append(f"theorem sample{i} : {claim} (mode {lit(k)}) := by\n  {proof}")
        results.append(dict(mode=str(k), determinant=str(det), claim=claim))
    lines += ["end", "end GlobalCheck", ""]
    return "\n".join(lines), dict(
        scope="Linear modal spectra only. Domain eigenvalues and nonlinear pattern formation require separate justification.",
        modes=results,
        determinant_coefficients=list(map(str, [t, -m, u * v])),
    )
