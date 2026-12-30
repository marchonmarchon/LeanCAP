"""Generate only from parsed exact values. Uploaded Lean source is never executed."""

from pathlib import Path
from fractions import Fraction as Q
import sympy as s

from nonlinear190 import q, lit, require
from polynomial1100 import read, show


def discover(d):
    """Search for a rational projection, accepting only a global dual proof."""
    from projection1110 import project
    from itertools import combinations

    require(
        set(d) == {"schema", "constraints", "weights", "nominal"},
        "projection search fields",
    )
    n = len(d["nominal"])
    require(
        1 <= n <= 8 and len(d["weights"]) == n and 1 <= len(d["constraints"]) <= 8,
        "projection dimensions",
    )
    xs = s.symbols("x:" + str(n))
    start = [s.Rational(q(v)) for v in d["nominal"]]
    weights = [s.Rational(q(v)) for v in d["weights"]]
    require(min(weights) > 0, "positive weights required")
    gs = [read(row, xs) for row in d["constraints"]]

    def candidates():
        yield start
        # Exact projections onto disjoint axis-aligned balls centered at zero.
        z = start[:]
        for g in gs:
            c = g.xreplace(dict.fromkeys(xs, 0))
            group = [x for x in xs if g.has(x)]
            if not group or c <= 0 or s.expand(g - c + sum(x * x for x in group)) != 0:
                continue
            norm = sum(z[xs.index(x)] ** 2 for x in group)
            if norm > c:
                for x in group:
                    z[xs.index(x)] *= s.sqrt(c / norm)
        yield z
        if n <= 3 and len(gs) <= 4:
            cost = sum((w * (x - u)) ** 2 for x, u, w in zip(xs, start, weights))
            for k in range(1, min(n, len(gs)) + 1):
                for active in combinations(gs, k):
                    ls = s.symbols("l:" + str(k))
                    obj = cost - sum(l * g for l, g in zip(ls, active))
                    eqs = [s.diff(obj, x) for x in xs] + list(active)
                    for seed in (start, [1] * n, [-1] * n):
                        try:
                            ans = s.nsolve(
                                eqs, xs + ls, list(seed) + [1] * k, prec=40, maxsteps=25
                            )
                            yield [
                                s.Rational(str(v)).limit_denominator(10000)
                                for v in ans[:n]
                            ]
                        except (
                            ValueError,
                            TypeError,
                            ZeroDivisionError,
                            ArithmeticError,
                        ):
                            continue

    for point in candidates():
        if not all(x.is_Rational for x in point):
            continue
        try:
            src, report = project(
                dict(d, schema="leancap.projection/1", witness=list(map(str, point)))
            )
            return src, dict(report, discovered=list(map(str, point)))
        except ValueError:
            pass
    raise ValueError("no rational point with global growth proof found")


def generate(d):
    template = Path(__file__).with_name("Flow.lean").read_text()
    prefix = (
        template + "\nnamespace GlobalCheck\nopen LeanCAP.Flow LeanCAP.Dynamics Real\n"
    )
    suffix = "\nend GlobalCheck\n"
    if d["schema"] == "leancap.map/2":
        a = q(d["parameter"])
        require(0 < a < 1, "require 0 < parameter < 1")
        if d["family"] == "flip" and set(d) == {"schema", "parameter", "family"}:
            body = f"""theorem result : ∃ x : ℝ, 0 < x ∧ x^2={lit(a)} ∧
  flipMap {lit(a)} x = -x ∧ flipMap {lit(a)} (-x) = x ∧
  HasDerivAt (flipMap {lit(a)} ∘ flipMap {lit(a)}) {lit((2 * a - 1) ** 2)} x ∧
  |{lit((2 * a - 1) ** 2)}| < 1 := by
  have h := flipPair {lit(a)} (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h"""
            return prefix + body + suffix, dict(
                scope="cubic flip pair", multiplier=str((2 * a - 1) ** 2)
            )
        require(
            d["family"] == "circle"
            and set(d) == {"schema", "parameter", "family", "rotation"},
            "expected circle or flip",
        )
        c, b = map(q, d["rotation"])
        require(
            c * c + b * b == 1 and c * b != 0 and c != Q(-1, 2),
            "use a nonresonant rotation through order four",
        )
        body = f"""theorem result :
  (∀ x y : ℝ, ((1+{lit(a)}-(x^2+y^2))*({lit(c)}*x-{lit(b)}*y))^2 +
  ((1+{lit(a)}-(x^2+y^2))*({lit(b)}*x+{lit(c)}*y))^2 =
  radiusMap {lit(a)} (x^2+y^2)) ∧ radiusMap {lit(a)} {lit(a)} = {lit(a)} ∧
  HasDerivAt (radiusMap {lit(a)}) (1-2*{lit(a)}) {lit(a)} ∧ |1-2*{lit(a)}| < 1 :=
  invariantCircle _ _ _ (by norm_num) (by norm_num) (by norm_num)"""
        return prefix + body + suffix, dict(
            scope="invariant circle in cubic rotation normal form",
            squared_radius=str(a),
            radial_multiplier=str(1 - 2 * a),
        )
    require(
        set(d) == {"schema", "field"} and len(d["field"]) == 2,
        "planar cubic field required",
    )
    x, y = s.symbols("x y")
    f, g = [read(row, (x, y)) for row in d["field"]]
    p = s.Poly(f, x, y)
    a, b, w, k = [p.coeff_monomial(z) for z in (x, x**3, y, x * x * y)]
    b, w, k = -b, -w, -k
    r = x * x + y * y
    require(
        a > 0
        and b > 0
        and w + k * a / b > 0
        and s.expand(f - ((a - b * r) * x - (w + k * r) * y)) == 0
        and s.expand(g - ((a - b * r) * y + (w + k * r) * x)) == 0,
        "not a supported positive rotating cubic",
    )
    A, B, W, K = map(lit, (a, b, w, k))
    body = f"""
noncomputable def speedSL (s : ℝ) := {W}+{K}*s
noncomputable def enteredX (x y : ℝ) := {show(f,(x,y))}
noncomputable def enteredY (x y : ℝ) := {show(g,(x,y))}
theorem coordinates (x y : ℝ) :
    enteredX x y = fx {A} {B} (fun _ => 1) speedSL x y ∧
    enteredY x y = fy {A} {B} (fun _ => 1) speedSL x y := by
  constructor <;> simp [enteredX,enteredY,fx,fy,speedSL] <;> ring
theorem radialTrap (X Y : ℝ → ℝ) (I : Set ℝ) (hI : Convex ℝ I)
    (dx : ∀ t ∈ I, HasDerivAt X (enteredX (X t) (Y t)) t)
    (dy : ∀ t ∈ I, HasDerivAt Y (enteredY (X t) (Y t)) t) :
    AntitoneOn (fun t => (X t^2+Y t^2-{A}/{B})^2) I := by
  apply trap {A} {B} ({A}/{B}) (by norm_num) (fun _ => 1) speedSL X Y
    (fun _ _ => one_pos) (Or.inr (by norm_num)) I hI
  · intro t ht; rw [← (coordinates (X t) (Y t)).1]; exact dx t ht
  · intro t ht; rw [← (coordinates (X t) (Y t)).2]; exact dy t ht
theorem result :
    ∃ T : ℝ, 0 < T ∧ T*speedSL ({A}/{B}) = 2*π ∧
    (∃ X Y : ℝ → ℝ, X 0 ≠ X (T/2) ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
    ∀ t, X t^2+Y t^2 = {A}/{B} ∧
      HasDerivAt X (enteredX (X t) (Y t)) t ∧
      HasDerivAt Y (enteredY (X t) (Y t)) t) ∧
    ∃ V : ℝ → ℝ, V 0=1 ∧ (∀ t, HasDerivAt V (-2*({A}/{B})*{B}*V t) t) ∧
      V T = exp (-2*({A}/{B})*{B}*T) ∧ 0 < V T ∧ V T < 1 := by
  obtain ⟨T,ht,hw,H⟩ := LeanCAP.Dynamics.cycle {A} {B} (by norm_num) (by norm_num)
    (fun _ => 1) speedSL (by norm_num [speedSL])
  obtain ⟨X,Y,ne,px,py,D⟩ := H
  refine ⟨T,ht,hw,⟨X,Y,ne,px,py,?_⟩,?_⟩
  · intro t
    rw [(coordinates (X t) (Y t)).1,(coordinates (X t) (Y t)).2]
    exact D t
  exact (multiplier (fun z => {B}*z-{A}) ({A}/{B}) {B} T (by norm_num)
    (by simpa using ((hasDerivAt_id' ({A}/{B})).const_mul {B}).sub_const {A})
    (by norm_num) (by norm_num) ht).2
"""
    return prefix + body + suffix, dict(
        scope="Stuart–Landau cycle and transverse linear response",
        squared_radius=str(a / b),
        period_pi=str(2 / (w + k * a / b)),
        exponent=str(-2 * a),
        angular_speed=[str(w), str(k)],
    )


def picard(d):
    from nonlinear190 import poly

    require(
        set(d) == {"schema", "field", "initial", "radius", "time"},
        "expected field, initial, radius, time",
    )
    n = len(d["field"])
    require(1 <= n <= 8 and len(d["initial"]) == n, "dimension mismatch")
    t, r = map(q, [d["time"], d["radius"]])
    require(r > 0 and t > 0, "positive radius and time required")
    c = list(map(q, d["initial"]))
    directory = Path(__file__).parent
    code = [
        (directory / "Flow.lean").read_text(),
        (directory / "Picard.lean").read_text(),
        "namespace GlobalCheck",
        "open LeanCAP.Flow Set Metric",
        "noncomputable section",
        "set_option maxHeartbeats 3000000",
        f"def center : Fin {n} → ℝ := ![" + ", ".join(map(lit, c)) + "]",
    ]
    bounds = []
    rows = []
    for row in d["field"]:
        p = poly(row, n)
        B = K = 0
        proof = f"(constantBound center {lit(r)} 0)"
        terms = ["0"]
        for powers, v in p.items():
            b, k = abs(v), 0
            term = lit(v)
            mul = f"(constantBound center {lit(r)} {term})"
            for j, m in enumerate(powers):
                for _ in range(m):
                    x = abs(c[j]) + r
                    b, k = b * x, b + x * k
                    term += f" * z {j}"
                    mul = f"({mul}.times (stateBound center {lit(r)} {j}))"
            B += b
            K += k
            proof = f"({proof}.plus {mul})"
            terms.append(term)
        rows.append(" + ".join(terms))
        bounds.append((B, K, proof))
    L = max(b for b, k, p in bounds)
    K = max(k for b, k, p in bounds)
    require(t * L <= r, "reduce time until speed bound times time fits the radius")
    code.extend(
        [
            f"def F (z : Fin {n} → ℝ) : Fin {n} → ℝ := ![" + ", ".join(rows) + "]",
            f"theorem result : ∃ y : ℝ → Fin {n} → ℝ, y 0 = center ∧ ∀ t ∈ Icc 0 {lit(t)},",
            f"    y t ∈ closedBall center {lit(r)} ∧ HasDerivWithinAt y (F (y t)) (Icc 0 {lit(t)}) t := by",
            f"  apply step F center {lit(r)} {lit(L)} {lit(K)} {lit(t)} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            "  intro i",
            "  fin_cases i",
        ]
    )
    for _, _, p in bounds:
        code.append(
            f"  · exact {p}.relax (by norm_num [center]) (by norm_num [center])"
        )
    code.extend(["end", "end GlobalCheck", ""])
    return "\n".join(code), dict(
        scope="solution exists on the closed time interval inside the sup-norm ball",
        radius=str(r),
        time=str(t),
        speed=str(L),
        lipschitz=str(K),
    )
