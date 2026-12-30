"""Residual-based a posteriori validation of polynomial predictor chains."""

from pathlib import Path
from fractions import Fraction as Q
from nonlinear190 import require, lit, q, poly
from polynomial1100 import s, show, derivative


def vec(v):
    return "![" + ", ".join(v) + "]"


def arc(d):
    require(
        set(d) == {"schema", "field", "initial", "step", "steps", "order"},
        "track input",
    )
    count, degree, h = d["steps"], d["order"], q(d["step"])
    n = len(d["field"])
    require(
        1 <= n <= 6
        and len(d["initial"]) == n
        and type(degree) is int
        and 1 <= degree <= 6
        and type(count) is int
        and 1 <= count <= 16
        and h > 0,
        "invalid segment request",
    )
    x = s.symbols("x:" + str(n))
    t = s.Symbol("t")
    point = list(map(q, d["initial"]))
    f = [
        sum(
            (
                s.Rational(v) * s.prod(z**j for z, j in zip(x, m))
                for m, v in poly(row, n).items()
            ),
            s.S.Zero,
        )
        for row in d["field"]
    ]
    root = Path(__file__).parent
    lines = [
        (root / p).read_text() for p in ("Flow.lean", "Picard.lean", "Segments.lean")
    ]
    lines += [
        "namespace GlobalCheck",
        "open LeanCAP.Flow Set Metric",
        "set_option maxHeartbeats 16000000",
        "set_option maxRecDepth 8000",
        f"abbrev Space := Fin {n} → ℝ",
        "def F (z : Space) : Space := "
        + vec([show(p, x, [f"(z {i})" for i in range(n)]) for p in f]),
    ]
    initial = vec([lit(v) for v in point])
    error = Q(0)
    report = []
    chain = []
    for j in range(count):
        # The proposed coefficients carry no proof authority.
        p = list(map(s.Rational, point))
        for m in range(degree):
            sub = dict(zip(x, p))
            p = [
                z + t ** (m + 1) * s.expand(v.xreplace(sub)).coeff(t, m) / (m + 1)
                for z, v in zip(p, f)
            ]
        dp = [s.diff(v, t) for v in p]
        shifted = dict(zip(x, [a + b for a, b in zip(x, p)]))
        G = [s.Poly(v.xreplace(shifted) - w, t, *x).terms() for v, w in zip(f, dp)]
        require(sum(map(len, G)) <= 160, "residual budget exceeded")
        r = error
        for _ in range(40):
            rows = []
            for g in G:
                B = K = 0
                for powers, v in g:
                    k = sum(powers[1:])
                    c = abs(Q(v)) * h ** powers[0]
                    B += c * r**k
                    if k:
                        K += k * c * r ** (k - 1)
                rows.append((B, K))
            L = max(z[0] for z in rows)
            K = max(z[1] for z in rows)
            if error + L * h <= r:
                break
            r = Q(-(-((error + L * h) * Q(9, 8) * 10**12) // 1), 10**12)
            require(r < 100, "reduce step size")
        else:
            raise ValueError("inclusion failed")
        end = [Q(v.subs(t, s.Rational(h))) for v in p]
        require(
            all(
                max(v.numerator.bit_length(), v.denominator.bit_length()) <= 1024
                for v in end
            ),
            "coefficient limit, reduce order or steps",
        )
        a, b = map(lit, [r, h])
        lines += [
            f"def p{j} (t : ℝ) : Space := "
            + vec([show(z, [t]) if z != 0 else "0" for z in p]),
            f"def dp{j} (t : ℝ) : Space := "
            + vec([show(z, [t]) if z != 0 else "0" for z in dp]),
            f"theorem diff{j} (t : ℝ) : HasDerivAt p{j} (dp{j} t) t := by",
            "  apply hasDerivAt_pi.mpr; intro i; fin_cases i",
        ]
        for z in p:
            der = derivative(z, [t], [], ["(hasDerivAt_id' t)"], "t")
            lines += [
                f"  · convert {der} using 1 <;> (try funext w) <;> simp [p{j},dp{j}] <;> ring"
            ]
        lines += [
            f"theorem piece{j} (x : Space) (hx : x ∈ closedBall ({vec(list(map(lit, point)))} : Space) {lit(error)}) :",
            f"    ∃ z ∈ closedBall ({vec(list(map(lit, end)))} : Space) {a}, Reach F {b} x z := by",
            f"  have bounds : ∀ t ∈ Icc 0 {b}, ∀ i, Bound 0 {a} (fun z => F (p{j} t+z) i - dp{j} t i) {lit(L)} {lit(K)} := by",
            "    intro t ht i; fin_cases i",
        ]
        for i, g in enumerate(G):
            proof = f"(constantBound (0 : Space) {a} 0)"
            terms = ["0"]
            for powers, v in g:
                if not v:
                    continue
                term = lit(v)
                m = f"(constantBound (0 : Space) {a} {term})"
                for idx, k in enumerate(powers):
                    for _ in range(k):
                        m = (
                            "("
                            + m
                            + ".times "
                            + (
                                f"(clockBound {n} {a} t {b} ht)"
                                if idx == 0
                                else f"(stateBound (0 : Space) {a} {idx - 1})"
                            )
                            + ")"
                        )
                        term += " * " + ("t" if idx == 0 else f"z {idx - 1}")
                terms.append(term)
                proof = f"({proof}.plus {m})"
            lines += [
                f"    · have e : (fun z : Space => F (p{j} t+z) {i} - dp{j} t {i}) = (fun z => "
                + " + ".join(terms)
                + ") := by",
                f"        funext z; simp [F,p{j},dp{j}] <;> ring",
                f"      change Bound 0 {a} (fun z : Space => F (p{j} t+z) {i} - dp{j} t {i}) _ _",
                f"      rw [e]; exact {proof}.relax (by norm_num) (by norm_num)",
            ]
        lines += [
            f"  have z0 : p{j} 0 = ({vec(list(map(lit, point)))} : Space) := by norm_num [p{j}]",
            f"  have z1 : p{j} {b} = ({vec(list(map(lit, end)))} : Space) := by norm_num [p{j}]",
            f"  rw [← z0] at hx; rw [← z1]",
            f"  obtain ⟨v,hv,w,_⟩ := track F p{j} dp{j} {a} {lit(error)} {lit(L)} {lit(K)} {b}",
            f"    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (diff{j})",
            f"    (by intro z; apply continuous_pi; intro i; fin_cases i <;> simp [F,p{j},dp{j}] <;> fun_prop) bounds x hx",
            "  exact ⟨v,hv,w⟩",
        ]
        chain.append(f"  obtain ⟨x{j + 1},h{j + 1},a{j}⟩ := piece{j} x{j} h{j}")
        point, error = end, r
        report.append(
            dict(center=list(map(str, end)), radius=str(error), time=str((j + 1) * h))
        )
    lines += [
        f"theorem result : ∃ z ∈ closedBall ({vec(list(map(lit, point)))} : Space) {lit(error)},",
        f"    Reach F {lit(count * h)} ({initial} : Space) z := by",
        f"  let x0 : Space := {initial}",
        "  have h0 : x0 ∈ closedBall x0 (0:ℝ) := mem_closedBall_self le_rfl",
        *chain,
        f"  rw [show {lit(count * h)} = "
        + " + ".join([lit(h)] * count)
        + " by norm_num]",
        f"  exact ⟨x{count},h{count},"
        + "".join(["("] * (count - 1))
        + "a0"
        + "".join(f".link a{i})" for i in range(1, count))
        + "⟩",
        "end GlobalCheck",
        "",
    ]
    if count == 1:
        lines.pop(-4)
    return "\n".join(lines), dict(
        scope="linked ODE solution segments with rigorous endpoint bounds",
        segments=report,
    )
