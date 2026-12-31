"""Shared research actions for the local workbench, CLI and reviewer."""

import csv
import hashlib
import io
import json
import math
import re
import tempfile
import zipfile
from pathlib import Path
from fractions import Fraction as Q

from audit170 import expression, require, analyze
from classify import strict
from nonlinear190 import q
from reconcile180 import certificate, replay
from studio.integrate import integrate, shoot

ROOT = Path(__file__).resolve().parents[1]


def encode(x):
    return (
        json.dumps(x, ensure_ascii=False, indent=2, allow_nan=False) + "\n"
    ).encode()


def parse(b):
    return json.loads(
        b,
        object_pairs_hook=strict,
        parse_constant=lambda _: (_ for _ in ()).throw(ValueError("finite JSON only")),
    )


def load_example(key):
    options = {
        "source": "Beta/source",
        "automatic": "Beta/auto",
        "locate": "Beta/locate",
        "diffusion": "Beta/diffusion",
        "brusselator": "203/brusselator",
        "coupledHopf": "203/coupledHopf",
        "bautin": "203/bautin",
        "cusp": "203/cusp",
        "floquet": "203/floquet",
        "lift": "203/lift",
        "rational": "203/rational",
        "ricker": "203/ricker",
        "forced": "202/forced",
        "track": "202/track",
        "logistic": "202/logistic",
        "adaptive": "202/adaptive",
        "variational": "202/variational",
        "energy": "202/energy",
        "structural": "180/chem-repair",
        "cycle": "200/stuart",
        "flip": "200/flip",
        "circle": "200/circle",
        "section": "200/section",
        "picard": "200/picard",
        "strong": "200/vdp1",
        "vdp": "200/vdp0.5",
        "search": "200/search",
        "gray": "170/gray-scott",
        "chem": "170/chemotaxis",
        "tube": "1110/tube",
        "grid": "1110/nearest",
        "hopf": "1100/focus",
        "repair": "180/gray-band",
        "coupled": "1100/quartic",
        "amplitude": "1110/radial",
        "orbit": "1100/invariant",
    }
    return parse((ROOT / ("examples" + options[key] + ".json")).read_bytes())


def extract(d):
    from investigate1100 import extract as read

    def side(k, root):
        raw = d[k]
        path = root / k
        path.write_text(raw["text"], encoding="utf8")
        spec = dict(
            file=k,
            parameters=raw["parameters"],
            language=raw["language"],
            locator=raw["locator"],
        )
        if spec["language"] == "julia":
            # Scalar Julia subset uses the same operators as the R reader.
            spec["language"] = "r"
        return read(root, spec, d["states"])

    with tempfile.TemporaryDirectory() as temp:
        parts, locations = {}, {}
        for key in ("left", "right"):
            parts[key], locations[key] = side(key, Path(temp))
    case = dict(
        schema="leancap.audit/1",
        doi=d["doi"],
        states=d["states"],
        point=d["point"],
        **parts,
    )
    return case, locations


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


def reconcile_case(case, bounds=None, tolerance="0"):
    r, _ = analyze(case)
    if bounds is None:
        bounds = {}
        for k, (u, v) in r["parameter_changes"].items():
            if u is not None and v is not None:
                a, b = sorted([Q(u), Q(v)])
                bounds[k] = [u, str(a), str(b), "1"]
    require(bounds, "specify adjustable parameters")
    return dict(
        schema="leancap.reconcile/1",
        source=case["doi"],
        vary=bounds,
        target=dict(audit=case, adjust="left", tolerance=tolerance),
    )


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
    # Compile fixed powers once. Only integer indices and validated exponents
    # are used here, never the original input expressions.
    terms = [
        [(float(Q(c)), tuple((i, v) for i, v in enumerate(k) if v)) for c, *k in row]
        for row in rows
    ]

    def f(z):
        values = []
        for row in terms:
            total = []
            for c, powers in row:
                product = 1
                for i, power in powers:
                    product *= z[i] if power == 1 else z[i] ** power
                total.append(c * product)
            values.append(sum(total))
        return values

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
    import sympy as sp

    field(model)  # validate names, dimensions and nominal values
    names = {
        name: sp.Symbol(name) for name in model["states"] + list(model["parameters"])
    }
    fixed = {
        names[key]: sp.Rational(q(value))
        for key, value in model["parameters"].items()
        if key != k
    }
    x, y = [names[key] for key in model["states"]]
    compiled = []
    for line in model["rhs"]:
        expr = expression(line.replace("^", "**"), "python", names).xreplace(fixed)
        terms = sp.Poly(expr, x, y).terms()
        require(
            len(terms) <= 16 and all(sum(m) <= 4 for m, c in terms),
            "scan supports up to 16 terms and degree four",
        )
        compiled.append(
            [(m, list(map(Q, sp.Poly(c, names[k]).all_coeffs()))) for m, c in terms]
        )

    def evaluate(row, value):
        result = []
        for powers, coefs in row:
            c = coefs[0]
            for cn in coefs[1:]:
                c = c * value + cn
            if c:
                result.append((float(c), *powers))
        return result

    for i in range(41):
        v = round(float(a + (b - a) * i / 40), 8)
        p, r = [evaluate(row, Q(format(v, ".8f"))) for row in compiled]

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


def proofs(d):
    from certify160 import generate

    schema = d["schema"]
    if schema == "leancap.audit/1":
        report, models = analyze(d)
        return {k: generate(json.dumps(m))[0] for k, m in models.items()}, report
    if schema in ("leancap.spectrum/1", "leancap.enclose/1"):
        src, r = generate(json.dumps(d))
    else:
        src, r = certificate(d)
    return {"claim": src}, r


def compute(d, check=False):
    if d["schema"] == "leandog.locate/2":
        from studio.assist import locate

        return locate(d), {}, {}
    if d["schema"] == "leandog.auto/2":
        from studio.assist import automatic

        return automatic(d, check)
    if d["schema"] == "leandog.source/2":
        from studio.exchange import extract as read_source

        imported = read_source(d)
        return dict(explore(imported), imported=imported), {}, {}
    if d["schema"] in ("leandog.hopf/2", "leandog.lift/2", "leandog.timed/2"):
        from studio.analytic import hopf, lifted, timed

        action = {
            "leandog.hopf/2": hopf,
            "leandog.lift/2": lifted,
            "leandog.timed/2": timed,
        }[d["schema"]]
        return action(d), {}, {}
    if d["schema"] in ("leandog.variational/2", "leandog.refine/2"):
        from studio.integrate import variational, refine

        return (
            (variational if d["schema"] == "leandog.variational/2" else refine)(d),
            {},
            {},
        )
    schema = d["schema"]
    if schema in ("leancap.flow/2", "leancap.section/2"):
        r = (integrate if schema == "leancap.flow/2" else shoot)(d)
        return r, {}, {}
    if schema == "leancap.model/2":
        return explore(d), {}, {}
    if schema == "leancap.sources/2":
        case, loc = extract(d)
        src, r = proofs(case)
        r.update(locations=loc, audit=case)
    else:
        src, r = proofs(d)
    logs = {k: replay(v) for k, v in src.items()} if check else {}
    if schema in ("leancap.audit/1", "leancap.sources/2"):
        r["scope"] = (
            "individual spectra at the entered point. Comparison and source transcription are outside Lean"
        )
    r["status"] = (
        ("conditional Lean replay" if r.get("conditional") else "Lean replay")
        if logs
        else "unverified proposal"
    )
    return r, src, logs


def trajectory_figure(r):
    """A self-contained vector plot of the first coordinate against time."""
    from xml.sax.saxutils import escape

    series = []
    for p in r["path"]:
        if isinstance(p, dict):
            l, h = map(Q, p["box"][0])
            series.append((float(Q(p["t"])), float(l), float(h)))
        else:
            series.append((p[0], p[1], p[1]))
    t = series[-1][0]
    low = min(p[1] for p in series)
    high = max(p[2] for p in series)
    if low == high:
        low -= 1
        high += 1
    X = lambda u: 80 + 700 * u / t
    Y = lambda y: 350 - 290 * (y - low) / (high - low)
    pts = lambda path, k: " ".join(f"{X(p[0]):.4f},{Y(p[k]):.4f}" for p in path)
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 820 410" width="820" height="410">',
        '<rect width="820" height="410" fill="white"/><g fill="#182e41" font-family="sans-serif" font-size="13">',
        '<text x="80" y="27">First coordinate · ' + escape(r["status"]) + "</text>",
    ]
    for i in range(6):
        x, y = X(t * i / 5), Y(low + (high - low) * i / 5)
        svg.extend(
            [
                f'<path d="M{x} 60 V350 M80 {y} H780" stroke="#dbe2e5"/>',
                f'<text text-anchor="middle" x="{x}" y="371">{t * i / 5:.4g}</text>',
                f'<text text-anchor="end" x="72" y="{y + 4}">{low + (high - low) * i / 5:.4g}</text>',
            ]
        )
    svg.extend(
        [
            '<text x="430" y="397">Time</text></g>',
            f'<polygon fill="#bee3de" points="{pts(series, 1)} {pts(reversed(series), 2)}"/>',
            *[
                f'<polyline fill="none" stroke="#007867" stroke-width="2" points="{pts(series, k)}"/>'
                for k in (1, 2)
            ],
            "</svg>",
        ]
    )
    return "\n".join(svg).encode()


def package(d, check):
    r, src, logs = compute(d, check)
    raw = encode(d)
    sha = lambda b: hashlib.sha256(b).hexdigest()
    files = {"input.json": raw, "report.json": encode(r)}
    files["environment.json"] = encode(
        dict(
            toolchain=(ROOT / "lean-toolchain").read_text().strip(),
            version=parse((ROOT / "rc/contract.json").read_bytes())["version"],
            dependencies=sha((ROOT / "requirements.lock").read_bytes()),
            source_manifest=sha((ROOT / "SHA256SUMS").read_bytes()),
        )
    )
    theorem_names = {
        k: re.findall(r"^theorem ([^ \n]+)", v, re.M) for k, v in src.items()
    }
    files["CITATION.cff"] = (ROOT / "CITATION.cff").read_bytes()
    files["statements.json"] = encode(theorem_names)
    for k, v in src.items():
        files[k + ".lean"] = v.encode()
    for k, v in logs.items():
        files[k + ".log"] = v.encode()
    files["methods.tex"] = (
        r"\paragraph{Computational methods} LeanDog 2.0 development build. "
        + r"Input SHA-256 \texttt{"
        + sha(raw)
        + "}. Evidence level: "
        + r["status"]
        + ". See report.json for scope and assumptions.\n"
    ).encode()
    files["README.txt"] = (
        b"Open this ZIP in LeanDog Studio Review or run leancap review FILE.zip. Only regenerated local proofs are executed. Inspect the input and theorem statements independently.\n"
    )
    if d["schema"] in ("leancap.model/2", "leandog.source/2"):
        from studio.exchange import exports

        files.update(exports(r.get("imported", d)))
    if "path" in r:
        files["trajectory.svg"] = trajectory_figure(r)
        out = io.StringIO()
        w = csv.writer(out)
        for row in r["path"]:
            w.writerow(
                [row["t"], *sum(row["box"], [])] if isinstance(row, dict) else row
            )
        files["trajectory.csv"] = out.getvalue().encode()
    # Keep report-derived tables independent of preview/replay status.
    from studio.exchange import tables

    files.update(tables(r))
    files["SHA256SUMS"] = "".join(
        sha(v) + "  " + k + "\n" for k, v in sorted(files.items())
    ).encode()
    require(len(files) <= 24 and sum(map(len, files.values())) <= 12_000_000,
            "evidence would exceed review limits. Reduce the input size or number of steps")
    b = io.BytesIO()
    with zipfile.ZipFile(b, "w", zipfile.ZIP_DEFLATED) as z:
        for k, v in files.items():
            item = zipfile.ZipInfo(k)
            z.writestr(item, v, compress_type=zipfile.ZIP_DEFLATED)
    require(b.tell() <= 4_000_000, "evidence exceeds 4 MB. Reduce the number of steps")
    return b.getvalue(), r


def review(data):
    require(len(data) <= 4_000_000, "evidence exceeds 4 MB")
    require(zipfile.is_zipfile(io.BytesIO(data)), "expected an evidence ZIP")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(
            len(z.infolist()) <= 24
            and len(set(z.namelist())) == len(z.namelist())
            and sum(i.file_size for i in z.infolist()) <= 12_000_000,
            "unsafe archive size or duplicates",
        )
        files = {k: z.read(k) for k in z.namelist()}
    require({"SHA256SUMS", "input.json", "report.json", "environment.json"} <= files.keys(),
            "incomplete evidence inventory")
    manifest = files.pop("SHA256SUMS")
    require(
        manifest
        == "".join(
            hashlib.sha256(v).hexdigest() + "  " + k + "\n"
            for k, v in sorted(files.items())
        ).encode(),
        "checksum mismatch",
    )
    d = parse(files["input.json"])
    report = parse(files["report.json"])
    # Recompute the proposal independently of any incoming assertion or Lean file.
    expected, r = package(d, False)
    with zipfile.ZipFile(io.BytesIO(expected)) as z:
        citation = z.read("CITATION.cff")
        fixed = set(z.namelist()) - {"SHA256SUMS", "methods.tex", "report.json"}
        env = parse(files["environment.json"])
        current = parse(z.read("environment.json"))
        if env.get("version") == "2.0.0-beta.1":
            historical = dict(
                current,
                version="2.0.0-beta.1",
                source_manifest="5867747ba0748bb8eb5ab9a21860ee2c8f0dade21871271d9036d7c6d03c6a4e",
            )
            citation = z.read("CITATION.cff").replace(b"2.0.0-rc.1", b"2.0.0-beta.1")
            require(env == historical and files.get("CITATION.cff") == citation,
                    "unrecognized Beta 1 environment or citation")
        elif env.get("version") == "2.0.0-alpha.3":
            historical = dict(
                current,
                version="2.0.0-alpha.3",
                source_manifest="13ad7c32cd1cf7d7b66468cfaedd3ede49dcccf9e47116c406d160aaacd323fd",
            )
            require(
                env == historical
                and d["schema"]
                not in {
                    "leandog.locate/2",
                    "leandog.auto/2",
                    "leandog.diffusion/2",
                    "leandog.source/2",
                },
                "unrecognized Alpha 3 environment",
            )
            fixed -= {
                "CITATION.cff",
                "results.csv",
                "results.tex",
                "rhs.py",
                "rhs.jl",
                "rhs.m",
                "rhs.R",
                "variables.csv",
            }
        else:
            require(
                env == current,
                "use the producing version to replay this source manifest",
            )
        require(
            all(files.get(k) == (citation if k == "CITATION.cff" else z.read(k))
                for k in fixed if k != "environment.json"),
            "regenerated evidence differs",
        )
    old = report.get("status")
    claim = r["status"] == "unverified proposal"
    require(
        old == r["status"]
        or (
            claim
            and old
            == ("conditional Lean replay" if r.get("conditional") else "Lean replay")
        ),
        "invalid prior status",
    )
    allowed = fixed | {"report.json", "methods.tex"}
    if claim and old != "unverified proposal":
        allowed.update(k[:-5] + ".log" for k in fixed if k.endswith(".lean"))
    require(
        files.get("methods.tex")
        == zipfile.ZipFile(io.BytesIO(expected))
        .read("methods.tex")
        .replace(r["status"].encode(), old.encode()),
        "methods differ from reported status",
    )
    require(
        set(files) == allowed and files["report.json"] == encode(dict(r, status=old)),
        "report differs from regenerated result",
    )
    fresh, _, logs = compute(d, True)
    return dict(
        report=fresh,
        input=d,
        checks=list(logs),
        previous=old,
        submittedVersion=env["version"],
        scope="Regenerated from input. Logs and prose have no authority. Authorship is unverified.",
    )
