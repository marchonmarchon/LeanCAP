"""Exact local jets and interval time changes for planar analytic models."""

from fractions import Fraction as Q
import sympy as sp
from nonlinear190 import require, q, poly
from polynomial1100 import linearsolve
from studio.integrate import shoot, integrate


def timed(d):
    require(set(d) == {"schema", "section", "denominator"}, "clock fields")
    terms = poly(d["denominator"], 2)

    def clock(box, f):
        lo = hi = 0
        for m, c in terms.items():
            v = f.point(c)
            for t, n in zip(box, m):
                for _ in range(n):
                    v = f.times(v, t)
            lo += v[0]
            hi += v[1]
        return Q(lo, f.S), Q(hi, f.S)

    r = shoot(d["section"], clock)
    return dict(
        r,
        scope="dx/dt = numerator / denominator. Window in rescaled time, periodBounds in physical time.",
    )


def lifted(d):
    """Lift functions of individual coordinates into polynomial auxiliary states."""
    require(
        set(d)
        == {"schema", "field", "initial", "features", "steps", "time", "bits", "order"},
        "lift input",
    )
    n = len(d["field"])
    require(
        len(d["initial"]) == n and 1 <= n <= 7 and 1 <= len(d["features"]) <= 7,
        "initial state and features",
    )
    init = d["initial"][:]
    rules = []
    for kind, i in d["features"]:
        require(type(i) is int and 0 <= i < n, "feature coordinate")
        z = q(init[i])
        j = len(init)
        if kind == "exp" and z == 0:
            init.append("1")
            rules.append((i, 1, j, 1))
        elif kind == "sincos" and z == 0:
            init.extend(["0", "1"])
            rules.extend([(i, 1, j + 1, 1), (i, -1, j, 1)])
        elif kind == "reciprocal" and z:
            init.append(str(1 / z))
            rules.append((i, -1, j, 2))
        elif kind == "log" and z == 1:
            init.extend(["0", "1"])
            rules.extend([(i, 1, j + 1, 1), (i, -1, j + 1, 2)])
        else:
            raise ValueError(
                "exp/sincos require initial coordinate 0, log requires 1, reciprocal requires nonzero"
            )
    require(len(init) <= 8, "lift exceeds eight states")
    field = d["field"][:]
    for i, sg, j, m in rules:
        out = []
        for powers, c in poly(field[i], len(init)).items():
            if c:
                k = list(powers)
                k[j] += m
                out.append([str(c * sg), *k])
        field.append(out or [["0"] + [0] * len(init)])
    r = integrate(
        {
            k: v
            for k, v in dict(
                d, schema="leancap.flow/2", field=field, initial=init
            ).items()
            if k != "features"
        }
    )
    return dict(
        r,
        scope="Polynomial lift by the chain rule. Original coordinates precede auxiliary values.",
        states=n,
        features=d["features"],
    )


def normal_form(F, z, A, tangent):
    """Simple Hopf pair with a strictly stable spectral complement."""
    n = A.rows
    t = sp.Symbol("lam")
    poly = A.charpoly(t).as_poly()
    pairs = [
        f
        for f, m in poly.factor_list()[1]
        if f.degree() == 2 and f.nth(1) == 0 and f.nth(0) > 0 and m == 1
    ]
    require(len(pairs) == 1, "need one simple pair with rational frequency squared")
    a = poly.exquo(pairs[0]).all_coeffs()

    # Leading principal minors of the Hurwitz matrix.
    def entry(i, j):
        k = 2 * j + 1 - i
        return a[k] if 0 <= k < len(a) else 0

    minors = [sp.Matrix(k, k, entry).det() for k in range(1, n - 1)]
    require(all(v > 0 for v in minors), "spectral complement is not strictly stable")
    w = sp.sqrt(pairs[0].nth(0))
    L = sp.I * w
    H = L * sp.eye(n) - A
    v = H.nullspace()[0]
    row = H.T.nullspace()[0].T
    row = sp.simplify(row / (row * v)[0])
    zero = dict.fromkeys(z, 0)

    def directional(f, d):
        return f.jacobian(z) * sp.Matrix(d)

    def action(f, d):
        return directional(f, [*d, 0])

    def B(v, u):
        return action(action(F, v), u).subs(zero)

    r = sp.simplify(
        sp.re((row * directional(action(F, v), [*tangent, 1]).subs(zero))[0])
    )
    require(r.is_positive or r.is_negative, "nontransverse pair")
    u = v.conjugate()
    C = action(action(action(F, v), v), u).subs(zero)
    h11 = -A.inv() * B(v, u)
    h20 = (2 * L * sp.eye(n) - A).inv() * B(v, v)
    g = (row * (C + 2 * B(v, h11) + B(u, h20)))[0]
    first = sp.simplify(sp.re(sp.expand_complex(g)) / (2 * w))
    require(
        first.is_positive or first.is_negative,
        "zero or unresolved first Lyapunov coefficient",
    )
    return dict(
        status="exact local jet · Python algebra",
        scope="Local Hopf tests under the classical Hopf theorem. No orbit enclosure.",
        branchTangent=list(map(str, tangent)),
        frequencySquared=str(w**2),
        crossingRate=str(r),
        firstLyapunov=str(first),
        eigenvector=list(map(str, v)),
        hurwitzMinors=list(map(str, minors)),
        criticality="supercritical" if first < 0 else "subcritical",
        cycleSide="above" if first * r < 0 else "below",
    )


def hopf(d):
    if set(d) == {"schema", "point", "field"} and d["point"] == "auto":
        return locate(d)
    n = len(d["field"])
    require(
        set(d) == {"schema", "field", "point"}
        and 2 <= n <= 6
        and len(d["point"]) == n + 1,
        "two to six states followed by the parameter",
    )
    labels = ("x", "y", "z", "u", "v", "w")[:n] + ("p",)
    z = sp.symbols(" ".join(labels))
    p = z[-1]
    x, y = z[:2]
    base = [sp.Rational(q(v)) for v in d["point"]]

    def jet(v):
        # Work in the total-degree-three quotient. Check domains before simplification.
        if isinstance(v, str):
            if v in labels:
                return base[labels.index(v)] + z[labels.index(v)]
            return sp.Rational(q(v))
        require(type(v) is list and 2 <= len(v) <= 3, "operator and arguments required")
        op = v[0]
        a = jet(v[1])
        if len(v) == 3:
            b = jet(v[2])
            if op == "+":
                return a + b
            if op == "-":
                return a - b
            require(op == "*", "use +, -, * or unary functions")
            return trunc(a * b)
        c = a.xreplace(dict.fromkeys(z, sp.Integer(0)))
        u = a - c
        if op == "inv":
            require(c != 0, "pole at the specified point")
            return trunc(1 / c - u / c**2 + u**2 / c**3 - u**3 / c**4)
        if op == "log":
            require(c == 1, "log argument must equal one at base")
            return trunc(u - u**2 / 2 + u**3 / 3)
        require(c == 0, "exp/sin/cos argument must vanish at base")
        if op == "exp":
            return trunc(1 + u + u**2 / 2 + u**3 / 6)
        if op == "cos":
            return trunc(1 - u**2 / 2)
        require(op == "sin", "unsupported function")
        return trunc(u - u**3 / 6)

    def trunc(f):
        return sum(
            (
                c * sp.prod(v**i for v, i in zip(z, powers))
                for powers, c in sp.Poly(f, *z).terms()
                if sum(powers) <= 3
            ),
            sp.S.Zero,
        )

    F = sp.Matrix([jet(row) for row in d["field"]])
    zero = dict.fromkeys(z, 0)
    require(F.subs(zero) == sp.zeros(n, 1), "nonzero equilibrium residual")
    J = F.jacobian(z[:-1])
    A = J.subs(zero)
    det = A.det()
    require(det != 0, "singular Jacobian")
    tangent = -A.inv() * F.diff(p).subs(zero)
    report = normal_form(F, z, A, tangent)
    if n > 2:
        return report
    rate = (
        sum(v * sp.diff(J.trace(), u).subs(zero) for v, u in zip([*tangent, 1], z)) / 2
    )
    require(rate != 0, "nontransverse crossing")
    a, b, c, _ = list(A)
    H2 = sp.sign(c) * (c * x * x - 2 * a * x * y - b * y * y)
    H = H2
    field = F.subs(p, 0)

    def lie(h):
        return sp.diff(h, x) * field[0] + sp.diff(h, y) * field[1]

    for degree in (3, 4):
        coef = sp.symbols("u:" + str(degree + 2))
        V = H + sum(coef[i] * x**i * y ** (degree - i) for i in range(degree + 1))
        beta = coef[-1] if degree == 4 else 0
        residual = sp.Poly(lie(V) - beta * H2**2, x, y)
        sol = linearsolve([v for m, v in residual.terms() if sum(m) == degree], coef)
        require(sol is not None, "focus unresolved")
        H = sp.expand(V.subs(sol))
    beta = sol[coef[-1]]
    require(beta != 0, "degenerate focus")
    require(
        all(
            sum(m) >= 5 or not v
            for m, v in sp.Poly(lie(H) - beta * H2**2, x, y).terms()
        ),
        "focus residual",
    )
    require(
        str(rate) == report["crossingRate"]
        and (beta < 0) == (report["criticality"] == "supercritical"),
        "inconsistent independent focus calculations",
    )
    return dict(report, quarticFocus=str(beta), energy=str(H))


def locate(d):
    """Find isolated rational Hopf candidates in two and three state polynomials."""
    n = len(d["field"])
    require(n in (2, 3), "automatic location supports two or three states")
    labels = ("x", "y", "z")[:n] + ("p",)
    z = sp.symbols(" ".join(labels))

    def build(v):
        if isinstance(v, str):
            return z[labels.index(v)] if v in labels else sp.Rational(q(v))
        require(
            type(v) is list and len(v) == 3 and v[0] in ("+", "-", "*"),
            "automatic location requires polynomial expressions",
        )
        a, b = build(v[1]), build(v[2])
        f = a + b if v[0] == "+" else a - b if v[0] == "-" else a * b
        require(
            sp.Poly(f, *z).total_degree() <= 4, "automatic location degree exceeds four"
        )
        return sp.expand(f)

    F = sp.Matrix([build(row) for row in d["field"]])
    c = F.jacobian(z[:-1]).charpoly().all_coeffs()
    crossing = c[1] if n == 2 else c[1] * c[2] - c[3]
    G = sp.groebner([*F, crossing], *z, order="lex", domain=sp.QQ)
    require(G.is_zero_dimensional, "need isolated candidates")

    def solve(sub):
        if len(sub) == len(z):
            if all(f.as_expr().subs(sub) == 0 for f in G.polys):
                yield [str(sub[v]) for v in z]
            return
        var = z[-1 - len(sub)]
        options = []
        for f in G.polys:
            g = f.as_expr().subs(sub)
            if g == 0:
                continue
            if not g.free_symbols:
                return
            if g.free_symbols == {var}:
                options.append(sp.Poly(g, var))
        if not options:
            return
        for root in sorted(min(options, key=lambda p: p.degree()).ground_roots()):
            yield from solve({**sub, var: root})

    valid = []
    for point in solve({}):
        try:
            valid.append(dict(hopf(dict(d, point=point)), point=point))
        except ValueError:
            continue
    require(valid, "no supported nondegenerate rational Hopf point")
    return dict(
        status="exact local jet · Python algebra",
        scope="Isolated rational candidates passing local Hopf tests. Irrational candidates excluded from search.",
        candidates=valid,
    )
