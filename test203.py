"""Independent closed forms, high-precision comparisons and bad inputs."""

from fractions import Fraction as Q
from decimal import Decimal, localcontext
from math import log, exp, cos, sin, pi
from studio.research import compute, load_example, package, review
from studio.integrate import exp_bounds


def run(name, **kwargs):
    return compute(dict(load_example(name), **kwargs))[0]


def inside(pair, x):
    assert Q(pair[0]) <= x <= Q(pair[1]), (pair, x)


def bad(k, **opts):
    try:
        run(k, **opts)
    except ValueError:
        return
    raise AssertionError((k, opts))


with localcontext() as ctx:
    ctx.prec = 128
    for i in range(-256, 257):
        x = Q(i, 7)
        lo, hi = exp_bounds(x)
        exact = Q((Decimal(i) / 7).exp())
        assert lo <= exact <= hi
    r = run("lift")
    inside(r["path"][-1]["box"][0], Q(Decimal(2).ln()))
    inside(r["path"][-1]["box"][1], 2)
    for features, init, expected in [
        ([["sincos", 0]], "0", [sin(0.5), cos(0.5)]),
        ([["log", 0]], "1", [log(1.5), 2 / 3]),
        ([["reciprocal", 0]], "1", [2 / 3]),
    ]:
        r = run(
            "lift",
            features=features,
            initial=[init],
            field=[[["1"] + [0] * (len(expected) + 1)]],
            order=5,
            steps=8,
        )
        for box, value in zip(r["path"][-1]["box"][1:], expected, strict=True):
            inside(box, value)
print("PASS 513 exp bounds and exp, reciprocal, log and sin/cos lift identities")

for k in ("brusselator", "coupledHopf"):
    assert [p["point"] for p in run(k, point="auto")["candidates"]] == [
        load_example(k)["point"]
    ]
    r = run(k)
    assert r["criticality"] == "supercritical" and r["cycleSide"] == "above"
    if k == "brusselator":
        # x=1, y=p, trace=p-2, determinant one.
        assert r["branchTangent"] == ["0", "1"] and r["crossingRate"] == "1/2"
        assert r["quarticFocus"] == "-3/4"
    else:
        # In cylindrical variables r'=r(p-z), z'=r²-z, θ'=1.
        assert r["hurwitzMinors"] == ["1"] and r["crossingRate"] == "1"
        assert r["firstLyapunov"] == "-4"
for n in range(2, 7):
    # Exact spectrum ±i and negative diagonal complement.
    names = ["x", "y", "z", "u", "v", "w"][:n]
    for sign in ["+", "-"]:
        radial = [sign, "p", ["+", ["*", "x", "x"], ["*", "y", "y"]]]
        field = [["-", ["*", "x", radial], "y"], ["+", ["*", "y", radial], "x"]] + [
            ["*", str(-i), names[i]] for i in range(2, n)
        ]
        r = run("brusselator", point=["0"] * (n + 1), field=field)
        assert r["criticality"] == ("supercritical" if sign == "-" else "subcritical")
        assert r["crossingRate"] == "1"
r = run(
    "brusselator",
    point=["0"] * 3,
    field=[["-", ["*", "p", "x"], "y"], ["+", "x", ["-", ["sin", "y"], "y"]]],
)
assert r["criticality"] == "supercritical"
print("PASS moving branch, coupled Hopf, trigonometric jet and 10 normal forms")

r = run("rational")
inside(r["periodBounds"], 4 * pi)
inside([r["multiplierLower"], r["multiplierUpper"]], exp(-4 * pi))
assert r["period"] == "minimal" and r["uniqueness"] == "unique in shooting bracket"
assert run("floquet")["multiplier_exp_pi"] == ["-4", "0"]
assert run("cusp")["roots"] == ["-3", "1", "2"]
assert run("cusp", roots=["-2", "1", "1"])["roots"] == ["-2", "1"]
for i in range(2, 24):
    x, y = map(Q, run("ricker", ratio=str(i))["points"])
    p = (i + 1) / (i - 1) * log(i)
    f = lambda t: t * exp(p * (1 - t))
    assert x != y and abs(f(x) - y) < 1e-12 and abs(f(y) - x) < 1e-12
for offset, count in [("0", 1), ("1/2", 2), ("1", 1), ("2", 1)]:
    r = run("bautin", offset=offset)
    assert len(r["cycles"]) == count
    for row in r["cycles"]:
        s = Q(row["radius_squared"])
        assert Q(r["a"]) + 2 * s - s * s == 0
        val = Q(row["exponent_factor"]) * exp(Q(row["exp_argument"]))
        assert abs(val - 2 * s * (2 - 2 * s) * exp(-s / 3) / (1 + s / 2)) < 1e-12
print(
    "PASS physical period, Floquet modes, cubic roots, 22 Ricker and four Bautin cases"
)

bad("brusselator", point=["1", "3", "2"])
bad("brusselator", field=["y", "x"], point=["0"] * 3)
bad("brusselator", field=[["*", "-1", "y"], "x"], point=["0"] * 3)
bad("brusselator", field=[["inv", "x"], "y"], point=["0"] * 3)
bad("brusselator", field=[["log", "x"], "y"], point=["0"] * 3)
bad("brusselator", field=[["-", ["*", "p", "x"], "y"], "x"], point=["0"] * 3)
bad("coupledHopf", field=load_example("coupledHopf")["field"][:2] + ["z"])
bad("lift", features=[["exp", True]])
bad("lift", initial=["1"])
bad("lift", features=[["reciprocal", 0]])
bad("rational", denominator=[["-1", 0, 0]])
bad("rational", denominator=[["1", 1, 0]])
bad("floquet", frequency="2")
bad("floquet", degree=True)
bad("floquet", curve=[[["0", 0, 0]], [["0", 0, 0]]])
bad("bautin", saturation="-1")
bad("bautin", b="-1", offset="0")
bad("bautin", omega="0")
bad("cusp", roots=["1", "2", "3"])
bad("ricker", ratio="1")
bad("ricker", ratio="3;quit")
for k in ["brusselator", "coupledHopf", "rational", "lift"]:
    blob, r = package(load_example(k), False)
    assert review(blob)["report"] == r
print("PASS 21 adverse cases and four independently regenerated packages")


# Independent Cartesian variational integration along the unit orbit.
def rhs(t, v):
    x, y = cos(t), sin(t)
    a, b = v
    return (-2 * x * x * a - (1 + 2 * x * y) * b, (1 - 2 * x * y) * a - 2 * y * y * b)


def plus(x, y, h):
    return tuple(a + h * b for a, b in zip(x, y))


N = 4096
h = 2 * pi / N
for v, lam in zip([(1, 0), (0, 1)], run("floquet")["exponents"]):
    start = v
    for i in range(N):
        t = i * h
        a = rhs(t, v)
        b = rhs(t + h / 2, plus(v, a, h / 2))
        c = rhs(t + h / 2, plus(v, b, h / 2))
        e = rhs(t + h, plus(v, c, h))
        v = plus(v, [u + 2 * r + 2 * s + w for u, r, s, w in zip(a, b, c, e)], h / 6)
    assert max(abs(x * exp(2 * pi * float(lam)) - y) for x, y in zip(start, v)) < 1e-10
d = load_example("floquet")
for row in d["field"]:
    for term in row:
        term.append(0)
d["curve"].append([["0", 0, 0]])
d["field"].append([["1", 0, 0, 1]])
assert compute(d)[0]["exponents"] == ["-2", "0", "1"]
print(
    "PASS independent monodromy integration, saddle frame and automatic Hopf location"
)
