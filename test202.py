"""Independent checks of the six Alpha 2 examples and failure paths."""

from fractions import Fraction as Q
from math import exp, cos, sin, sqrt
from studio.research import compute, load_example


def run(k, **changes):
    return compute(dict(load_example(k), **changes))[0]


def inside(x, pair):
    a, b = map(Q, pair)
    return a <= x <= b


def rk(f, t, x, h):
    def shift(v, s):
        return [a + s * b for a, b in zip(x, v, strict=True)]

    a = f(t, x)
    b = f(t + h / 2, shift(a, h / 2))
    c = f(t + h / 2, shift(b, h / 2))
    d = f(t + h, shift(c, h))
    return shift(
        [i + 2 * j + 2 * k + l for i, j, k, l in zip(a, b, c, d, strict=True)], h / 6
    )


r = run("track")
z = [2.0, 0.0]
for i, row in enumerate(r["segments"], 1):
    for j in range(128):
        z = rk(lambda t, u: [-u[1], u[0] + (1 - u[0] ** 2) * u[1]], 0, z, 1 / 4096)
    assert Q(row["time"]) == Q(i, 32)
    assert (
        max(abs(x - Q(y)) for x, y in zip(z, row["center"], strict=True))
        < Q(row["radius"])
        < Q(1, 1000)
    )

r = run("forced")


def rhs(t, x):
    return t * (1 - t) / 10 - x / 5 - x * x / 20


def period(x):
    for j in range(256):
        x = rk(lambda t, u: [rhs(t, u[0])], j / 256, [x], 1 / 256)[0]
    return x


x, y = 0.07, 0.10
assert x < period(x) < period(y) < y
assert ((period(y) - period(x)) / (y - x)) ** 2 < Q(r["squared_contraction"])
for _ in range(130):
    x = period(x)
assert 0.07 < x < 0.1 and abs(period(x) - x) < 1e-12
for label, sign in [("lower", 1), ("upper", -1)]:
    c = list(map(Q, r[label]["coefficients"]))
    for j in range(257):
        t = Q(j, 256)
        p = sum(v * t**i for i, v in enumerate(c))
        dp = sum(i * v * t ** (i - 1) for i, v in enumerate(c) if i)
        assert sign * (rhs(t, p) - dp) > 0
r = run("energy")
assert list(map(Q, r["weights"])) == [Q(1, 2), 1] and Q(r["rate"]) == 2
for i in range(-20, 21):
    for j in range(-20, 21):
        x, y = Q(i, 5), Q(j, 5)
        assert x * (-x + 2 * y - x**3) + 2 * y * (-x - 2 * y) <= -2 * (
            x * x / 2 + y * y
        )
r = run("logistic")
a = 3.2
assert all(
    inside((1 + a + s * sqrt((a - 3) * (a + 1))) / (2 * a), box)
    for s, box in zip((-1, 1), r["boxes"], strict=True)
)
assert abs(4 + 2 * a - a * a) < Q(r["multiplier_bound"]) < 1
assert run("logistic", period=4, coefficients=["0", "3.5", "-3.5"])["period"] == 4
r = run("adaptive")
assert len(r["attempts"]) > 1 and Q(r["attempts"][-1]["width"]) <= Q("1e-9")
assert inside(1 / (1 + 4 * exp(-2)), r["path"][-1]["box"][0])
r = run("variational", field=[[["-1", 0, 1]], [["1", 1, 0]]], order=5)
c, s = cos(0.25), sin(0.25)
for col, expected in zip(r["jacobian"], [[c, s], [-s, c]], strict=True):
    assert all(inside(x, b) for x, b in zip(expected, col, strict=True))
for k, args in [
    ("logistic", dict(period=4)),
    ("logistic", dict(period=True)),
    ("logistic", dict(coefficients=["0", "2"])),
    ("forced", dict(interval=["0.01", "0.02"])),
    ("forced", dict(linear="0")),
    ("forced", dict(margin="0")),
    ("energy", dict(field=[[["1", 1]]])),
    ("energy", dict(field=[[["-1", 3]]])),
    ("track", dict(step="2")),
    ("track", dict(steps=False)),
    ("adaptive", dict(width="0")),
    ("variational", dict(initial=["1"])),
]:
    try:
        run(k, **args)
    except ValueError:
        continue
    raise AssertionError((k, args))
print(
    "PASS independent RK4, residuals, decay, cycle, refinement, fundamental matrix and 12 negative inputs"
)
