"""Independent analytic, numerical, mutation and hostile bundle checks."""

from fractions import Fraction as Q
from pathlib import Path
import hashlib
import io
import math
import sys
import zipfile

import mpmath as mp
from studio.research import (
    load_example,
    compute,
    package,
    review,
    reconcile_case,
    encode,
    parse,
    field,
    extract,
)
from studio.integrate import integrate, shoot
from studio.server import batch


def reject(f, *args):
    try:
        f(*args)
    except (ValueError, KeyError, TypeError):
        return
    raise AssertionError(f)


def numerical_return(mu, x):
    # Independent RK4 on x'' = mu(1-x²)x' - x with a downward velocity crossing.
    h = 1 / 10000
    v = t = acc = 0.0

    def slope(x, v):
        return v, mu * (1 - x * x) * v - x, mu * (1 - x * x)

    for i in range(80000):
        a, b, c = slope(x, v)
        d, e, f = slope(x + h * a / 2, v + h * b / 2)
        g, j, k = slope(x + h * d / 2, v + h * e / 2)
        m, n, p = slope(x + h * g, v + h * j)
        nx = x + h * (a + 2 * d + 2 * g + m) / 6
        nv = v + h * (b + 2 * e + 2 * j + n) / 6
        change = h * (c + 2 * f + 2 * k + p) / 6
        if v > 0 >= nv:
            w = v / (v - nv)
            return x + w * (nx - x), t + w * h, acc + w * change
        x, v, t, acc = nx, nv, t + h, acc + change
    raise AssertionError("missed crossing")


def check_section(key, mu):
    d = load_example(key)
    r = shoot(d)
    parts = sorted(r["cover"], key=lambda p: Q(p["interval"][0]))
    a, b = map(Q, d["interval"])
    assert Q(parts[0]["interval"][0]) == a and Q(parts[-1]["interval"][1]) == b
    assert all(x["interval"][1] == y["interval"][0] for x, y in zip(parts, parts[1:]))
    assert r["stability"] == "attracting"
    for init, pair in zip([a, b], r["endpoints"]):
        x, t, v = numerical_return(mu, float(init))
        assert Q(pair[0]) <= x <= Q(pair[1])
        assert Q(d["window"][0]) < t < Q(d["window"][1])
    x = float((a + b) / 2)
    for _ in range(7):
        x, t, v = numerical_return(mu, x)
    assert a < x < b
    p = next(p for p in parts if Q(p["interval"][0]) <= x <= Q(p["interval"][1]))
    assert Q(p["image"][0]) <= x <= Q(p["image"][1])
    assert Q(p["window"][0]) <= t <= Q(p["window"][1])
    assert v <= Q(p["divUpper"]) < 0
    assert Q(p["divLower"]) <= v
    assert Q(r["multiplierLower"]) <= math.exp(v) <= Q(r["multiplierUpper"])
    assert Q(r["periodBounds"][0]) <= t <= Q(r["periodBounds"][1])
    assert r["period"] == "minimal" and r["uniqueness"] == "unique in shooting bracket"
    print("PASS independent shooting", mu, len(parts), x, t, math.exp(v), flush=True)


def forge(blob, key, new):
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        files = {k: z.read(k) for k in z.namelist() if k != "SHA256SUMS"}
    files[key] = new
    files["SHA256SUMS"] = "".join(
        hashlib.sha256(v).hexdigest() + "  " + k + "\n"
        for k, v in sorted(files.items())
    ).encode()
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w") as z:
        for k, v in files.items():
            z.writestr(k, v)
    return b.getvalue()


def tests():
    mp.mp.dps = 80
    flow = parse(Path("examples200/flow.json").read_bytes())
    for bits in (48, 96, 192):
        r = integrate(dict(flow, bits=bits))
        for step in r["path"]:
            z = 1 / (1 + 4 * mp.exp(-mp.mpf(step["t"])))
            for box in [step["box"], step["tube"]]:
                if box:
                    a, b = map(mp.mpf, box[0])
                    assert a <= z <= b
    print("PASS 99 logistic endpoint bounds")
    # Negative coefficient, rational constant and independent 2D analytic rotation.
    r = integrate(dict(flow, field=[[["-1", 0, 1]], [["1", 1, 0]]], initial=["1", "0"]))
    for step in r["path"]:
        t = mp.mpf(step["t"])
        for z, pair in zip([mp.cos(t), mp.sin(t)], step["box"]):
            a, b = map(mp.mpf, pair)
            assert a <= z <= b
    for edit in [
        dict(bits=True),
        dict(time="-1"),
        dict(steps=0),
        dict(initial=[]),
        dict(order=1),
        dict(time="1/0"),
        dict(field=[[["1", -1]]]),
    ]:
        reject(integrate, dict(flow, **edit))
    assert review(package(flow, False)[0])["report"] == integrate(flow)
    for key, mu in [("vdp", 0.5), ("strong", 1)]:
        check_section(key, mu)
    d = load_example("section")
    assert shoot(d)["stability"] == "attracting"
    reject(shoot, dict(d, interval=["1.2", "1.4"]))
    reject(shoot, dict(d, window=["0.1", "0.2"]))
    reject(shoot, dict(d, field=[[["1", 0, 1]], [["-1", 1, 0]]]))
    reject(shoot, dict(load_example("strong"), steps=267))
    for k in ("flip", "circle"):
        for a in ("0", "1", "-1", "0; exact False"):
            reject(compute, dict(load_example(k), parameter=a))
    reject(compute, dict(load_example("circle"), rotation=["1", "1"]))
    sl = load_example("cycle")
    sl["field"][1][0][0] = "3"
    reject(compute, sl)
    search = compute(load_example("search"))[0]
    assert search["discovered"] == ["1", "0", "1", "0"] and search["minimum"] == "5"
    ellipse = dict(
        schema="leancap.search/2",
        nominal=["5", "0"],
        weights=["1", "1"],
        constraints=[[["4", 0, 0], ["-1", 2, 0], ["-4", 0, 2]]],
    )
    assert compute(ellipse)[0]["discovered"] == ["2", "0"]
    reject(parse, '{"x":0,"x":1}')
    reject(field, dict(states=["x"], parameters={}, rhs=['__import__("os")']))
    d = load_example("gray")
    assert compute(reconcile_case(d))[0]["nearest"] == ["3129/50000"]
    assert compute(load_example("structural"))[0]["nearest"] == ["1/20"]
    assert [r["status"] for r in batch([d, {}, load_example("flip")])] == [
        "unverified proposal",
        "unresolved",
        "unverified proposal",
    ]
    src = dict(
        language="julia",
        locator="fixture",
        parameters=["a"],
        text="a=1\ndx=a*x-y\ndy=x+a*y",
    )
    case = dict(
        schema="leancap.sources/2",
        states=["x", "y"],
        doi="10.0000/test",
        point=["0", "0"],
        left=src,
        right=dict(src, text=src["text"].replace("a=1", "a=-1")),
    )
    assert compute(case)[0]["classification_changed"]
    reject(extract, dict(case, left=dict(src, text=src["text"] + "\na=2")))
    blob, report = package(load_example("flip"), False)
    for key, v in [
        ("claim.lean", b"axiom injected : False"),
        ("../file", b"x"),
        ("report.json", encode(dict(report, status="Lean replay", multiplier="99"))),
    ]:
        reject(review, forge(blob, key, v))
    if "--lean" in sys.argv:
        assert review(blob)["report"]["status"] == "Lean replay"
        for model in (case, load_example("cycle"), load_example("tube")):
            buf, r = package(model, True)
            assert review(buf)["report"] == r
    print(
        "PASS domain, false-return, active-set, input, extraction and forged-package controls"
    )


if __name__ == "__main__":
    tests()
