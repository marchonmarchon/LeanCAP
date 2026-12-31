"""Beta 1 independent controls and failure-path tests."""

import json, subprocess, sys, zipfile, io, tempfile
from pathlib import Path
from fractions import Fraction as Q
from unittest.mock import patch
from studio.exchange import extract, exports
from studio.assist import select
from studio.research import compute, encode, load_example, field, package, review
from studio.server import batch
from test200 import forge

rejected = 0


def reject(fn, *args):
    global rejected
    try:
        fn(*args)
    except (ValueError, TypeError, KeyError, SyntaxError):
        rejected += 1
        return
    raise AssertionError(str(fn))


source = load_example("source")
model = extract(source)
assert model["source"]["lines"] == {"A": 1, "B": 2, "dx": 3, "dy": 4}
assert model["source"]["locator"] == source["locator"]
for lang in ("python", "r", "julia", "matlab", "latex"):
    text = "A = 1\nB = 2\ndx = A - (B+1)*x+x^2*y\ndy = B*x-x^2*y"
    if lang == "python":
        text = text.replace("^", "**")
    if lang == "matlab":
        text = text.replace("*", ".*").replace("^", ".^").replace("\n", ";\n")
    if lang == "r":
        text = text.replace(" = ", " <- ")
    m = extract(dict(source, language=lang, text=text))
    assert field(m) == field(model)
for tail in [
    "dx = 2",
    "x = 3",
    'exec("pass")',
    "bad = call()",
    "a = 1/0",
    "a = nan",
    "a = 1e-2",
    "if x > 0:",
    "a.b = 3",
    "m = 0; print(4)",
]:
    reject(extract, dict(source, text=source["text"] + "\n" + tail))
for change in [
    dict(states=["x", "x"]),
    dict(initial=["0"]),
    dict(locator=""),
    dict(language="shell"),
    dict(steps=False),
    dict(text="dx = 1"),
    dict(text="dx = undeclared\ndy = 0"),
]:
    reject(extract, dict(source, **change))
assert select(model, "stability")["case"] is None
s = select(model)
assert s["case"]["time"] == "1/32" and s["attempts"]
auto = load_example("automatic")
assert compute(auto)[0]["claim"] == "Stable"
assert compute(dict(auto, goal="cycle"))[0]["status"] == "unresolved"
assert compute(dict(auto, goal="interval"))[0]["status"].startswith("interval")
assert select(auto["model"], "decay")["case"]["schema"] == "leandog.energy/2"
reject(select, model, "unsupported")
diff = load_example("diffusion")
assert [r["claim"] for r in compute(diff)[0]["modes"]] == [
    "Stable",
    "Quiet",
    "Growing",
    "Quiet",
    "Stable",
]
for k in range(101):
    x = Q(k, 100)
    r = compute(dict(diff, modes=[str(x)]))[0]["modes"][0]
    assert Q(r["determinant"]) == 10 * (x - Q(1, 5)) * (x - Q(1, 2))
for changes in [
    dict(point=["1", "1"]),
    dict(diffusion=["0", "1"]),
    dict(modes=["-1"]),
    dict(modes=[]),
    dict(modes=["1"] * 65),
]:
    reject(compute, dict(diff, **changes))
blob, r = package(model, False)
assert review(blob)["report"] == r
assert package(model, False)[0] == blob
for file in (
    "rhs.py",
    "rhs.jl",
    "rhs.R",
    "rhs.m",
    "variables.csv",
    "trajectory.svg",
    "trajectory.csv",
    "environment.json",
):
    reject(review, forge(blob, file, b"changed"))
with patch(
    "studio.server.isolated",
    side_effect=[dict(report=dict(status="test")), ValueError("step failed")],
) as call:
    results = batch([model, {}, model])
    assert call.call_count == 2 and [r["status"] for r in results] == [
        "test",
        "unresolved",
        "test",
    ]
    assert "Shorten" in results[1]["next"]
with tempfile.TemporaryDirectory() as root:
    out = Path(root)

    def cli(*args):
        return subprocess.run([sys.executable, "leandog", *args], capture_output=True)

    assert (
        cli("convert", "examplesBeta/source.json", out / "input.json").returncode == 0
    )
    assert (
        cli("convert", "examplesBeta/source.json", out / "input.json").returncode != 0
    )
    assert cli("auto", out / "input.json", out / "plan.json").returncode == 0
    assert json.loads((out / "plan.json").read_text())["report"]["selection"] == s
    assert cli("bundle", out / "input.json", out / "input.zip").returncode == 0
    assert json.loads(cli("review", out / "input.zip").stdout)["report"] == r
print(
    "PASS Beta input and evidence controls",
    rejected,
    "rejections, 101 mode comparisons, CLI, five readers and batch order",
)

# 300 independent sign controls. Similarity preserves the spectrum.
for i in range(1, 101):
    for rate, status in ((-1, "Stable"), (0, "Quiet"), (1, "Growing")):
        # Conjugate [[rate,-1],[1,rate]] by [[1,i],[0,1]].
        case = dict(
            schema="leancap.spectrum/1",
            point=["0", "0"],
            field=[
                [[str(rate + i), 1, 0], [str(-1 - i * i), 0, 1]],
                [["1", 1, 0], [str(rate - i), 0, 1]],
            ],
        )
        assert compute(case)[0]["claim"] == status
print("PASS 300 balanced spectral controls")
locate = load_example("locate")
blob, r = package(locate, False)
assert r["candidates"][0]["point"] == ["1", "2", "2"]
assert review(blob)["report"] == r
reject(review, forge(blob, "hopf.csv", b"bad"))
reject(compute, dict(locate, parameter="missing"))
reject(compute, dict(locate, interval=["3", "4"]))
print("PASS Hopf selection, interval filters and table forgery rejection")
