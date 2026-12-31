"""Frozen Alpha 3 field, exploration and scan reference."""
import math,re
from fractions import Fraction as Q
from audit170 import expression,require
from nonlinear190 import q

def field(d):
    import sympy as sp

    states = d["states"]
    params = d["parameters"]
    keys = states + list(params)
    require(
        1 <= len(states) <= 8
        and len(params) <= 12
        and len(set(keys)) == len(keys)
        and all(re.fullmatch("[a-zA-Z][a-zA-Z0-9_]{0,30}", k) for k in keys)
        and len(d["rhs"]) == len(states),
        "state names or RHS dimensions",
    )
    names = {k: sp.Symbol(k) for k in keys}
    xs = [names[k] for k in states]
    fixed = {names[k]: sp.Rational(q(v)) for k, v in params.items()}
    rows = []
    for line in d["rhs"]:
        f = expression(line.replace("^", "**"), "python", names).xreplace(fixed)
        p = sp.Poly(f, *xs)
        rows.append(
            [[str(c), *m] for m, c in p.terms() if c] or [["0"] + [0] * len(xs)]
        )
    return rows


def explore(d):
    rows = field(d)
    initial = list(map(q, d["initial"]))
    require(len(initial) == len(rows), "one initial value per state")
    t = q(d["time"])
    n = d.get("steps", 500)
    require(
        0 < t <= 500 and type(n) is int and 10 <= n <= 5000,
        "time or steps outside budget",
    )
    terms = [[(float(Q(c)), k) for c, *k in row] for row in rows]

    def f(z):
        return [
            sum(c * math.prod(v**i for i, v in zip(k, z) if i) for c, k in row)
            for row in terms
        ]

    h = float(t / n)
    z = list(map(float, initial))
    out = []

    def shift(v, w):
        return [a + w * b for a, b in zip(z, v)]

    for i in range(n + 1):
        require(
            all(math.isfinite(v) and abs(v) < 1e8 for v in z),
            "trajectory diverged, reduce time or step",
        )
        out.append([i * h, *z])
        if i < n:
            a = f(z)
            b = f(shift(a, h / 2))
            c = f(shift(b, h / 2))
            e = f(shift(c, h))
            z = shift([u + 2 * v + 2 * w + x for u, v, w, x in zip(a, b, c, e)], h / 6)
    return dict(status="numerical RK4", field=rows, path=out)


def sweep(d):
    """Planar equilibrium search by multistart Newton. No completeness claim."""
    from nonlinear190 import poly

    model = d["model"]
    k = d["parameter"]
    require(
        k in model["parameters"] and len(model["states"]) == 2,
        "select a planar parameter",
    )
    a, b = map(q, d["interval"])
    require(a < b, "increasing scan range required")
    out = []
    seeds = []
    for i in range(41):
        v = round(float(a + (b - a) * i / 40), 8)
        rows = field(
            dict(model, parameters={**model["parameters"], k: format(v, ".8f")})
        )
        p, r = [[(float(c), *m) for m, c in poly(row, 2).items()] for row in rows]

        def val(P, x, y):
            return (
                sum(c * x**j * y**l for c, j, l in P),
                sum(c * j * x ** (j - 1) * y**l for c, j, l in P if j),
                sum(c * l * x**j * y ** (l - 1) for c, j, l in P if l),
            )

        pts = []
        for x, y in seeds + [
            (x, y)
            for x in (-3.0, -1.0, 0.0, 1.0, 3.0)
            for y in (-3.0, -1.0, 0.0, 1.0, 3.0)
        ]:
            for _ in range(25):
                if max(abs(x), abs(y)) > 1e5:
                    break
                u, m, n = val(p, x, y)
                w, o, s = val(r, x, y)
                det = m * s - n * o
                if max(abs(u), abs(w)) < 1e-10:
                    if all(math.hypot(x - X, y - Y) > 1e-4 for X, Y in pts):
                        pts.append((x, y))
                        kind = (
                            "unstable"
                            if det < -1e-8 or m + s > 1e-8
                            else "stable"
                            if det > 1e-8 and m + s < -1e-8
                            else "critical"
                        )
                        out.append([v, x, y, kind, m + s, det])
                    break
                if abs(det) < 1e-12:
                    break
                x, y = x - (s * u - n * w) / det, y - (m * w - o * u) / det
        seeds = pts[:25]
    return dict(status="numerical · sampled Newton roots", points=out)
