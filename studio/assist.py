"""Choose supported claims explicitly and retain the unsuccessful search attempts."""

from fractions import Fraction as Q
from nonlinear190 import q, require


def guidance(error):
    message = str(error)
    for keys, hint in [
        (
            ("equilibrium", "residual at point"),
            "Set the initial values to an exact steady state, or choose a trajectory check.",
        ),
        (
            ("Riccati", "rotating", "Stuart", "cubic field"),
            "The cycle shortcut requires a rotating cubic. Use a return section with a transverse crossing for other planar fields.",
        ),
        (
            ("weight", "decay", "indefinite"),
            "Diagonal energy search was inconclusive. Try the equilibrium spectrum or a short trajectory.",
        ),
        (
            ("section", "transvers", "crossing", "displacement"),
            "Inspect the trajectory and bracket a single upward crossing of y = 0. Narrow the initial interval.",
        ),
        (
            ("step", "Picard", "width", "tube", "budget", "speed"),
            "Shorten the time horizon or reduce the step. Check for a blow-up before increasing precision.",
        ),
        (
            ("rational", "polynomial", "expression", "power"),
            "Use fixed decimals or fractions, explicit multiplication and integer powers. Check symbol names.",
        ),
        (
            ("lean", "Lean", "kernel"),
            "Check the pinned toolchain with install.sh. A preview has no proof status.",
        ),
    ]:
        if any(k in message for k in keys):
            return hint
    return "Check dimensions and required fields against the nearest example. Failure gives no exclusion."


def select(model, goal="auto", width="0.000001"):
    from studio.research import field, compute
    from studio.exchange import extract

    if model["schema"] == "leandog.source/2":
        model = extract(model)
    require(model["schema"] == "leancap.model/2", "choose an explorer model")
    rows = field(model)
    n = len(rows)
    init = [str(q(v)) for v in model["initial"]]
    require(
        len(init) == n and 0 < q(model["time"]) <= 500,
        "check initial state and duration",
    )
    attempts = []

    def try_case(label, case):
        try:
            report, src, _ = compute(case)
        except (ValueError, ArithmeticError, TypeError, IndexError, KeyError) as exc:
            attempts.append(
                dict(method=label, reason=str(exc)[:240], next=guidance(exc))
            )
            return None
        return dict(
            method=label,
            case=case,
            attempts=attempts,
            scope=report.get("scope", report.get("claim", report["status"])),
            evidence=report["status"],
            proofAvailable=bool(src),
        )

    require(
        goal in ("auto", "stability", "cycle", "decay", "segment", "interval"),
        "unknown analysis goal",
    )
    choices = [
        ("cycle", "Rotating cubic cycle", dict(schema="leancap.stuart/2", field=rows)),
        (
            "stability",
            "Spectrum at initial state",
            dict(schema="leancap.spectrum/1", field=rows, point=init),
        ),
        ("decay", "Global energy decay", dict(schema="leandog.energy/2", field=rows)),
    ]
    for target, label, case in choices:
        if goal in ("auto", target) and (
            goal != "auto"
            or (target == "decay" or n == 2 or target == "stability" and n == 3)
        ):
            result = try_case(label, case)
            if result:
                return result
    if goal in ("auto", "segment"):
        for i in range(8):
            duration = min(q(model["time"]), Q(1, 16)) / 2**i
            case = dict(
                schema="leancap.picard/2",
                field=rows,
                initial=init,
                radius="1/4",
                time=str(duration),
            )
            result = try_case("Local solution through t = " + str(duration), case)
            if result:
                return result
    if goal == "interval":
        flow = dict(
            schema="leancap.flow/2",
            field=rows,
            initial=init,
            time=model["time"],
            bits=80,
            steps=32,
            order=7,
        )
        result = try_case(
            "Adaptive full trajectory",
            dict(schema="leandog.refine/2", flow=flow, width=width),
        )
        if result:
            return result
    return dict(method="Unresolved", attempts=attempts, case=None, proofAvailable=False)


def automatic(d, check):
    from studio.research import compute

    require(set(d) == {"schema", "model", "goal", "width"}, "automatic check fields")
    plan = select(d["model"], d["goal"], d["width"])
    if not plan["case"]:
        return dict(status="unresolved", selection=plan), {}, {}
    report, src, logs = compute(plan["case"], check)
    return dict(report, selection=plan), src, logs


def locate(d):
    """Translate a user-selected continuation parameter to an exact Hopf search."""
    from studio.research import field
    from studio.analytic import hopf
    from audit170 import expression
    import sympy as sp
    from functools import reduce

    model = d["model"]
    field(model)
    n = len(model["states"])
    k = d["parameter"]
    require(
        set(d) == {"schema", "model", "parameter", "interval"}
        and n in (2, 3)
        and k in model["parameters"],
        "select a two or three state model and a parameter",
    )
    lo, hi = map(q, d["interval"])
    require(lo < hi, "increasing parameter interval required")
    names = {j: sp.Symbol(j) for j in model["states"] + list(model["parameters"])}
    fixed = {
        names[j]: sp.Rational(q(c)) for j, c in model["parameters"].items() if j != k
    }
    symbols = [names[j] for j in model["states"] + [k]]
    labels = list("xyz"[:n]) + ["p"]

    def tree(row):
        f = expression(row.replace("^", "**"), "python", names).xreplace(fixed)
        terms = []
        for powers, c in sp.Poly(f, *symbols).terms():
            t = str(c)
            for name, e in zip(labels, powers):
                for _ in range(e):
                    t = ["*", t, name]
            terms.append(t)
        return reduce(lambda u, v: ["+", u, v], terms)

    r = hopf(
        dict(
            schema="leandog.hopf/2",
            point="auto",
            field=[tree(line) for line in model["rhs"]],
        )
    )
    points = [v for v in r["candidates"] if lo <= Q(v["point"][-1]) <= hi]
    require(
        points,
        "no supported isolated rational Hopf point in this interval. Try a wider range or a supplied point.",
    )
    return dict(r, candidates=points, parameter=k, coordinates=model["states"] + [k])
