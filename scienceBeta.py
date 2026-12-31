"""Independent SciPy comparison on the complete archived 1.7 corpus."""

import hashlib, json, csv, sys
from fractions import Fraction as Q
from pathlib import Path
from time import perf_counter
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigvals
from studio.research import compute


def compare(d):
    n = len(d["point"])
    p = np.array([float(Q(x)) for x in d["point"]])
    rows = [[(float(Q(c)), np.array(m)) for c, *m in row] for row in d["field"]]

    def rhs(t, x):
        return np.array([sum(c * np.prod(x**m) for c, m in row) for row in rows])

    # Complex-step differentiation on the raw archive input, independent of symbolic differentiation.
    J = np.column_stack([rhs(0, p + 1e-24j * v).imag / 1e-24 for v in np.eye(n)])
    r = compute(d)[0]
    ref = np.array([[float(Q(v)) for v in row] for row in r["jacobian"]])
    assert np.allclose(J, ref, rtol=1e-12, atol=1e-12)
    roots = eigvals(J).real
    if r["claim"] == "Enclosed":
        a, b = map(Q, r["real_part"])
        assert roots.min() >= float(a) - 1e-10 and roots.max() <= float(b) + 1e-10
    else:
        assert r["claim"] == (
            "Growing"
            if roots.max() > 1e-9
            else "Stable"
            if roots.max() < -1e-9
            else "Quiet"
        )
    initial = [str(Q(z) + Q(i + 1, 100)) for i, z in enumerate(d["point"])]
    x = np.array([float(Q(z)) for z in initial])
    t = perf_counter()
    sol = solve_ivp(
        rhs, (0, 1 / 64), x, method="DOP853", rtol=1e-13, atol=1e-15, max_step=1 / 1024
    )
    assert sol.success
    scipy = perf_counter() - t
    t = perf_counter()
    flow = compute(
        dict(
            schema="leancap.flow/2",
            initial=initial,
            field=d["field"],
            time="1/64",
            steps=4,
            order=4,
            bits=80,
        )
    )[0]
    elapsed = perf_counter() - t
    box = np.array([[float(Q(v)) for v in ab] for ab in flow["path"][-1]["box"]])
    endpoint = sol.y[:, -1]
    # Record raw misses separately from roundoff-level disagreement.
    miss = max(
        0.0, float(max(np.max(box[:, 0] - endpoint), np.max(endpoint - box[:, 1])))
    )
    assert miss < 1e-12, miss
    return (
        dict(
            states=n,
            claim=r["claim"],
            max_real=f"{max(roots):.10g}",
            max_width=f"{max(box[:, 1] - box[:, 0]):.5g}",
            outside=f"{miss:.5g}",
        ),
        scipy,
        elapsed,
    )


def main():
    result = []
    times = []
    for file in sorted(Path("examples170/corpus").glob("*.json")):
        raw = file.read_bytes()
        r, a, b = compare(json.loads(raw))
        times.append((a, b))
        result.append(
            dict(system=file.stem, sha256=hashlib.sha256(raw).hexdigest(), **r)
        )
    assert len(result) == 23
    with Path("benchmarks/scienceBeta.csv").open() as baseline:
        archived = list(csv.DictReader(baseline))
    for actual, expected in zip(result, archived, strict=True):
        for key in ("system", "sha256", "states", "claim"):
            assert str(actual[key]) == expected[key], (actual, key)
        assert np.isclose(
            float(actual["max_real"]), float(expected["max_real"]), rtol=1e-8, atol=1e-9
        )
        assert actual["max_width"] == expected["max_width"]
    with open(sys.argv[1], "x", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=list(result[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(result)
    print(
        "PASS SciPy spectral/trajectory cross-check",
        len(result),
        "raw outside",
        sum(float(r["outside"]) > 0 for r in result),
        "median milliseconds DOP853 / Taylor",
        np.median(times, axis=0) * 1000,
    )


if __name__ == "__main__":
    main()
