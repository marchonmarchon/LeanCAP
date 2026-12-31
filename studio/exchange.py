"""Restricted scalar source ingestion and parameterized solver exports."""

import ast, csv, hashlib, io, re
from fractions import Fraction as Q
from audit170 import expression, require
from nonlinear190 import q


def extract(spec):
    """Every non-comment assignment must be accounted for. Never execute input."""
    import sympy as sp
    from studio.research import field

    require(
        set(spec)
        == {
            "schema",
            "text",
            "language",
            "states",
            "initial",
            "time",
            "steps",
            "locator",
        }
        and spec["schema"] == "leandog.source/2",
        "source fields",
    )
    raw = spec["text"]
    lang = spec["language"]
    states = spec["states"]
    require(
        lang in ("python", "julia", "r", "latex", "matlab")
        and type(raw) is str
        and 0 < len(raw) <= 32768,
        "source size or language",
    )
    require(
        type(states) is list
        and 1 <= len(states) <= 8
        and all(
            type(k) is str and re.fullmatch("[a-zA-Z][a-zA-Z0-9_]{0,30}", k)
            for k in states
        )
        and len(set(states)) == len(states),
        "state names",
    )
    require(
        type(spec["locator"]) is str and 0 < len(spec["locator"].strip()) <= 512,
        "supply a source locator",
    )
    require(
        type(spec["initial"]) is list
        and len(spec["initial"]) == len(states)
        and all(q(v) is not None for v in spec["initial"])
        and 0 < q(spec["time"]) <= 500
        and type(spec["steps"]) is int
        and 10 <= spec["steps"] <= 5000,
        "initial values, time or step count",
    )
    loc, params, eq = {}, {}, {}
    for i, line in enumerate(raw.splitlines(), 1):
        line = line.split("%" if lang in ("latex", "matlab") else "#")[0].strip()
        if not line:
            continue
        if lang == "latex":
            line = (
                line.strip("$")
                .replace(r"\[", "")
                .replace(r"\]", "")
                .replace("&", "")
                .rstrip(chr(92))
                .strip()
            )
            line = re.sub(r"\\dot\{([A-Za-z]\w*)\}", r"d\1", line)
            line = re.sub(r"\\frac\{d([A-Za-z]\w*)\}\{dt\}", r"d\1", line)
        match = re.fullmatch(
            r"([A-Za-z][A-Za-z0-9_]*)\s*(?:=|<-)\s*(.+)", line.removesuffix(";")
        )
        require(
            match,
            f"Line {i} needs one scalar assignment. Remove executable statements.",
        )
        name, value = match.groups()
        require(
            name not in loc and name not in states,
            f"Line {i} repeats or overwrites {name}",
        )
        loc[name] = i
        if name in ["d" + s for s in states]:
            eq[name[1:]] = value
        else:
            try:
                q(value)
            except ValueError:
                raise ValueError(
                    f"Line {i} needs a fixed decimal or fraction for {name}"
                ) from None
            params[name] = value
    require(
        set(eq) == set(states),
        "missing derivatives " + ", ".join("d" + s for s in states if s not in eq),
    )
    names = {k: sp.Symbol(k) for k in states + list(params)}
    rhs = []
    for k in states:
        try:
            s, _ = expression(eq[k], "r" if lang == "julia" else lang, names, tree=True)
        except (SyntaxError, ValueError) as exc:
            raise ValueError(
                f"Line {loc['d' + k]} for d{k} requires explicit polynomial multiplication and declared names. {exc}"
            ) from None
        rhs.append(s)
    model = dict(
        schema="leancap.model/2",
        states=states,
        initial=spec["initial"],
        parameters=params,
        rhs=rhs,
        time=spec["time"],
        steps=spec["steps"],
    )
    field(model)
    model["source"] = dict(
        locator=spec["locator"],
        language=lang,
        lines=loc,
        sha256=hashlib.sha256(raw.encode()).hexdigest(),
    )
    return model


def exports(model):
    """Build portable functions from validated numeric literals and indices only."""
    import sympy as sp
    from studio.research import field

    field(model)
    states = model["states"]
    params = model["parameters"]
    names = {k: sp.Symbol(k) for k in states + list(params)}
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["role", "index_one_based", "name", "exact_value"])
    for kind, keys, values in [
        ("state", states, model["initial"]),
        ("parameter", list(params), params.values()),
    ]:
        for i, (key, value) in enumerate(zip(keys, values, strict=True), 1):
            w.writerow([kind, i, key, str(q(value))])
    result = {"variables.csv": buf.getvalue().encode()}
    trees = [
        expression(line.replace("^", "**"), "python", names, tree=True)
        for line in model["rhs"]
    ]
    for lang in ("py", "jl", "m", "R"):

        def number(v):
            a = Q(v)
            return f"({a.numerator}.0/{a.denominator}.0)"

        def render(t):
            if isinstance(t, ast.Name):
                key, seq = ("z", states) if t.id in states else ("p", list(params))
                idx = seq.index(t.id) + (lang != "py")
                return f"{key}({idx})" if lang == "m" else f"{key}[{idx}]"
            if isinstance(t, ast.Constant):
                return number(ast.get_source_segment(src, t))
            if isinstance(t, ast.UnaryOp):
                return (
                    "("
                    + ("-" if isinstance(t.op, ast.USub) else "+")
                    + render(t.operand)
                    + ")"
                )
            op = {
                ast.Add: "+",
                ast.Sub: "-",
                ast.Mult: "*",
                ast.Div: "/",
                ast.Pow: "**" if lang == "py" else "^",
            }[type(t.op)]
            right = str(t.right.value) if isinstance(t.op, ast.Pow) else render(t.right)
            return "(" + render(t.left) + op + right + ")"

        rows = []
        for src, tree in trees:
            rows.append(render(tree))

        def vector(vals):
            vals = list(vals)
            if lang == "R":
                return "c(" + ",".join(vals) + ")"
            if lang == "m":
                return "[" + ";".join(vals) + "]"
            return "[" + ",".join(vals) + "]"

        par = vector(map(number, params.values()))
        init = vector(map(number, model["initial"]))
        vec = vector(rows)
        if lang == "py":
            code = f"initial = {init}\nparameters = {par}\ndef rhs(t, z, p=None):\n    if p is None: p = parameters\n    return {vec}\n"
        elif lang == "jl":
            code = f"initial = {init}\nparameters = {par}\nrhs(z, p, t) = {vec}\n"
        elif lang == "m":
            code = f"function [dz,z0,p] = rhs(t,z,p)\nz0 = {init};\nif nargin < 2, z = z0; end\nif nargin < 3, p = {par}; end\ndz = {vec};\nend\n"
        else:
            code = f"initial <- {init}\nparameters <- {par}\nrhs <- function(t,z,p=parameters) list({vec})\n"
        result["rhs." + lang] = code.encode()
    return result


def tables(r):
    # Whitelist scalar scientific properties. Never include arbitrary source prose.
    if "coordinates" in r and "candidates" in r:
        buf = io.StringIO()
        writer = csv.writer(buf)
        writer.writerow(r["coordinates"] + ["crossingRate", "criticality", "cycleSide"])
        for a in r["candidates"]:
            writer.writerow(
                a["point"] + [a["crossingRate"], a["criticality"], a["cycleSide"]]
            )
        return {"hopf.csv": buf.getvalue().encode()}
    cols = (
        "claim",
        "period",
        "period_pi",
        "criticality",
        "frequencySquared",
        "crossingRate",
        "firstLyapunov",
        "cycleSide",
        "rate",
        "stability",
        "multiplierUpper",
        "multiplierLower",
        "uniqueness",
        "classification_changed",
        "equivalent_at_parameters",
    )
    rows = [(k, str(r[k])) for k in cols if k in r and type(r[k]) in (str, int, bool)]
    if "modes" in r and type(r["modes"]) is list:
        rows.extend(
            ("mode " + m["mode"], m["claim"])
            for m in r["modes"]
            if isinstance(m, dict) and "mode" in m and "claim" in m
        )
    if not rows:
        return {}

    def tex(v):
        return "".join(
            chr(92) + x
            if x in "_$#%&{}"
            else (r"\textasciicircum{}" if x == "^" else x)
            for x in v
        )

    buf = io.StringIO()
    out = csv.writer(buf)
    out.writerow(["property", "value"])
    out.writerows(rows)
    lines = [r"\begin{tabular}{ll}", r"Property & Value \\ \hline"]
    lines.extend(tex(k) + " & " + tex(v) + r" \\" for k, v in rows)
    lines.append(r"\end{tabular}")
    return {
        "results.csv": buf.getvalue().encode(),
        "results.tex": ("\n".join(lines) + "\n").encode(),
    }
