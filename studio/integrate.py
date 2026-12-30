"""Outward-rounded fixed-point Taylor integration of autonomous polynomial systems.

All interval endpoints are integers in units of 2^-bits. Picard inclusion
precedes each step. A Taylor coefficient evaluated over the entire tube
bounds the Taylor remainder, including for non-point initial data.
"""

from fractions import Fraction as Q
from audit170 import require
from nonlinear190 import q, poly


class Taylor:
    def __init__(self, field, bits=96, order=9):
        require(
            type(bits) is int
            and 48 <= bits <= 256
            and type(order) is int
            and 2 <= order <= 18,
            "precision or order outside limits",
        )
        self.S = 1 << bits
        self.order = order
        n = len(field)
        require(1 <= n <= 8, "one to eight equations")
        self.rows = [
            [
                (self.point(c), tuple(i for i, e in enumerate(k) for _ in range(e)))
                for k, c in poly(row, n).items()
                if c
            ]
            for row in field
        ]

        # Topologically sorted monomial DAG shared by the vector field and Jacobian.
        self.bits = bits
        self.nodes = []
        slots = {(i,): i for i in range(n)}

        def slot(p):
            if not p:
                return n
            if p not in slots:
                left, right = slot(p[:1]), slot(p[1:])
                slots[p] = n + 1 + len(self.nodes)
                self.nodes.append((left, right))
            return slots[p]

        self.output = [[(c, slot(p)) for c, p in row] for row in self.rows]
        # Compile constant scaling once. Keep the order of every rounding.
        self.scaled = [
            [
                (c[0] >> bits if c[0] == c[1] and c[0] % self.S == 0 else None, c, m)
                for c, m in row
            ]
            for row in self.output
        ]
        self.pairs = [tuple((j, k - j) for j in range(k + 1)) for k in range(order)]
        self.jac = []
        for row in self.rows:
            entries = {}
            for (a, b), p in row:
                for i in sorted(set(p)):
                    k = p.count(i)
                    j = p.index(i)
                    entries.setdefault(i, []).append(((a, b), p[:j] + p[j + 1 :], k))
            self.jac.append(entries)

    def point(self, v):
        z = v * self.S
        return z // 1, -(-z // 1)

    def times(self, a, b):
        x, y = a
        u, v = b
        if x >= 0:
            lo = x * u if u >= 0 else y * u
            hi = y * v if v >= 0 else x * v
        elif y <= 0:
            lo = x * v if v >= 0 else y * v
            hi = y * u if u >= 0 else x * u
        elif u >= 0:
            lo, hi = x * v, y * v
        elif v <= 0:
            lo, hi = y * u, x * u
        else:
            lo, hi = min(x * v, y * u), max(x * u, y * v)
        return lo >> self.bits, -((-hi) >> self.bits)

    def field_value(self, box):
        # Picard iteration needs only the field, without higher jet allocations.
        mul = self.times
        slots = [*box, (self.S, self.S)]
        for i, j in self.nodes:
            slots.append(mul(slots[i], slots[j]))
        result = []
        for row in self.scaled:
            l = h = 0
            for scale, c, m in row:
                x, y = slots[m]
                if scale is None:
                    a, b = mul(c, (x, y))
                    l += a
                    h += b
                elif scale >= 0:
                    l += x * scale
                    h += y * scale
                else:
                    l += y * scale
                    h += x * scale
            result.append((l, h))
        return result

    def coeff(self, initial, degree):
        jets = [[v] for v in initial]
        jets.append([(self.S, self.S)] + [(0, 0)] * degree)
        n = len(initial) + 1
        jets.extend([] for _ in self.nodes)
        mul = self.times
        for k in range(degree):
            for i, (a, b) in enumerate(self.nodes, n):
                left, right = jets[a], jets[b]
                l = h = 0
                # Symmetric convolution halves the work for squares.
                if a == b:
                    for j in range((k + 1) // 2):
                        x, y = mul(left[j], left[k - j])
                        l += x
                        h += y
                    l += l
                    h += h
                    if k % 2 == 0:
                        mid = left[k // 2]
                        x, y = mul(mid, mid)
                        l += x
                        h += y
                else:
                    for j, r in self.pairs[k]:
                        x, y = mul(left[j], right[r])
                        l += x
                        h += y
                jets[i].append((l, h))
            for i, row in enumerate(self.scaled):
                l = h = 0
                for scale, c, m in row:
                    v = jets[m][k]
                    if scale is not None:
                        x, y = v if scale >= 0 else (v[1], v[0])
                        l += scale * x
                        h += scale * y
                    else:
                        x, y = mul(c, v)
                        l += x
                        h += y
                jets[i].append((l // (k + 1), -(-h // (k + 1))))
        return jets[: n - 1]

    def advance(self, box, dt):
        step = self.point(dt)
        tube = box
        for _ in range(12):
            nxt = []
            for (l, h), j in zip(box, self.field_value(tube)):
                a, b = self.times((0, step[1]), j)
                nxt.append((l + a, h + b))
            if all(c < a and b < d for (c, d), (a, b) in zip(tube, nxt)):
                break
            tube = []
            for (l, h), (a, b) in zip(box, nxt):
                pad = max(4, (b - a) // 8)
                require(max(abs(a), abs(b)) < self.S * 10**10, "tube too large")
                tube.append((a - pad, b + pad))
        else:
            raise ValueError("Picard inclusion failed")
        jets = self.coeff(box, self.order - 1)
        bounds = self.coeff(tube, self.order)

        def evaluate(z):
            out = []
            for jet, rem in zip(jets, bounds):
                v = rem[-1]
                for l, h in reversed(jet):
                    a, b = self.times(v, z)
                    v = l + a, h + b
                out.append(v)
            return out

        # Center the Euler part. Preserve cancellations between x and h*f(x).
        center = [((a + b) // 2,) * 2 for a, b in box]
        drift = self.field_value(center)
        endpoint = []
        for i, (jet, rem, row) in enumerate(zip(jets, bounds, self.rows)):
            v = rem[-1]
            for l, h in reversed(jet[2:]):
                a, b = self.times(v, step)
                v = l + a, h + b
            a, b = self.times(v, step)
            l, h = drift[i]
            a, b = self.times((a + l, b + h), step)
            a += center[i][0]
            b += center[i][0]
            for j, (l, h) in enumerate(box):
                dl = dh = 0
                if j != i and j not in self.jac[i]:
                    continue
                for c, seq, multiplicity in self.jac[i].get(j, ()):
                    for m in seq:
                        c = self.times(c, box[m])
                    dl += multiplicity * c[0]
                    dh += multiplicity * c[1]
                u, v = self.times(step, (dl, dh))
                eye = self.S if i == j else 0
                x, y = self.times(
                    (u + eye, v + eye), (l - center[j][0], h - center[j][0])
                )
                a += x
                b += y
            endpoint.append((a, b))
        return endpoint, evaluate((0, step[1])), [b[1] for b in bounds]

    def run(self, initial, duration, count):
        require(
            type(count) is int and 1 <= count <= 512 and 0 < duration <= 100,
            "use 1–512 steps over (0,100]",
        )
        require(len(initial) == len(self.rows), "initial dimension")
        box = [self.point(x) for x in initial]
        t, h = Q(0), duration / count
        yield t, box, None, None
        for _ in range(2048):
            try:
                new, tube, speeds = self.advance(box, min(h, duration - t))
            except ValueError:
                h /= 2
                require(h >= duration / 2048, "inclusion failed after subdivision")
                continue
            t = min(t + h, duration)
            box = new
            yield t, box, tube, speeds
            if t == duration:
                return
        raise ValueError("step budget exceeded")

    def bounds(self, box):
        return [[str(Q(l, self.S)), str(Q(h, self.S))] for l, h in box]


def integrate(d):
    require(
        set(d) == {"schema", "field", "initial", "time", "steps", "bits", "order"}
        and d["schema"] == "leancap.flow/2",
        "invalid flow input",
    )
    engine = Taylor(d["field"], d["bits"], d["order"])
    path = []
    for t, box, tube, _ in engine.run(
        list(map(q, d["initial"])), q(d["time"]), d["steps"]
    ):
        path.append(
            dict(
                t=str(t),
                box=engine.bounds(box),
                tube=engine.bounds(tube) if tube else None,
            )
        )
    return dict(status="interval enclosure · Python arithmetic", path=path)


def exp_bounds(x):
    """Rational exponential bounds by Taylor and geometric majorant."""
    x = Q(x)
    require(abs(x) <= 256, "exponent outside enclosure budget")
    # Truncate exp(|x|/256) then square eight times with directed rounding.
    t = abs(x) / 256
    v = term = Q(1)
    for i in range(1, 25):
        term = term * t / i
        v += term
    lo, hi = v, v + term * t / 25 * 2
    S = 1 << 160
    for _ in range(8):
        lo = Q(lo * lo * S // 1, S)
        hi = Q(-(-hi * hi * S // 1), S)
    return (lo, hi) if x >= 0 else (1 / hi, 1 / lo)


def shoot(d, clock=None):
    """All initial x in the bracket must cross y=0 in the same time window.
    Endpoint signs imply a periodic trajectory by the intermediate value theorem.
    A negative integral of divergence gives the planar transverse multiplier < 1.
    """
    require(
        set(d) == {"schema", "field", "interval", "window", "steps", "order", "bits"}
        and d["schema"] == "leancap.section/2"
        and len(d["field"]) == 2,
        "planar section",
    )
    l, r = map(q, d["interval"])
    start, end = map(q, d["window"])
    n = d["steps"]
    require(
        0 < l < r and 0 < start < end <= 100 and type(n) is int and 2 <= n <= 1024,
        "positive bracket and window required",
    )
    f = Taylor(d["field"], d["bits"], d["order"])
    dt = end / n
    require((start / dt).denominator == 1, "window must align with steps")

    def divergence(box):
        a = b = 0
        for i, row in enumerate(f.rows):
            for c, p in row:
                if i not in p:
                    continue
                indices = list(p)
                indices.remove(i)
                for j in indices:
                    c = f.times(c, box[j])
                a += p.count(i) * c[0]
                b += p.count(i) * c[1]
        return a, b

    def passage(u, v):
        box = [(f.point(u)[0], f.point(v)[1]), (0, 0)]
        start_speed = f.field_value(box)[1]
        require(start_speed[0] > 0, "initial section not transverse")
        start_speed = start_speed[1]
        first = True
        hits = []
        acc = low = 0
        tlo = thi = Q(0)
        for i in range(n):
            if i * dt == start:
                require(box[1][1] < 0, "window begins too late or enclosure too wide")
            box, tube, speeds = f.advance(box, dt)
            if (
                2 * i < n
                and tube[1][0] <= 0 <= tube[1][1]
                and tube[0][0] <= v * f.S
                and tube[0][1] >= u * f.S
            ):
                if i != 0 or speeds[1][0] <= 0:
                    first = False
            dl, div = f.times(f.point(dt), divergence(tube))
            slow, fast = clock(tube, f) if clock else (1, 1)
            require(slow > 0, "time change denominator crosses zero")
            if i * dt >= start:
                require(speeds[1][0] > 0, "window lacks upward transversality")
                if tube[1][0] <= 0 <= tube[1][1]:
                    hits.append(
                        (
                            tube[0],
                            acc + max(0, div),
                            i,
                            speeds[1][0],
                            low + min(0, dl),
                            tlo,
                            thi + fast * dt,
                        )
                    )
            acc += div
            low += dl
            tlo += slow * dt
            thi += fast * dt
        require(box[1][0] > 0 and hits, "crossing not enclosed")
        return (
            (min(x[0] for x, *_ in hits), max(x[1] for x, *_ in hits)),
            max(h[1] for h in hits),
            [str(hits[0][2] * dt), str((hits[-1][2] + 1) * dt)],
            first,
            Q(start_speed, min(h[3] for h in hits)),
            min(h[4] for h in hits),
            [str(hits[0][5]), str(hits[-1][6])],
        )

    a, *_ = passage(l, l)
    b, *_ = passage(r, r)
    require(
        (a[0] > l * f.S and b[1] < r * f.S) or (a[1] < l * f.S and b[0] > r * f.S),
        "no strict displacement sign change",
    )
    # Cover the entire section, never infer continuity from just the endpoints.
    todo = [(l, r)]
    pieces = []
    for _ in range(127):
        u, v = todo.pop()
        try:
            image, bound, window, first, ratio, lower, physical = passage(u, v)
        except ValueError:
            mid = (u + v) / 2
            todo.extend([(u, mid), (mid, v)])
            continue
        pieces.append(
            dict(
                interval=[str(u), str(v)],
                window=window,
                image=f.bounds([image])[0],
                divUpper=str(Q(bound, f.S)),
                divLower=str(Q(lower, f.S)),
                physicalPeriod=physical,
                halfPeriodExcluded=first,
                # Liouville determinant times initial/final normal speed.
                slopeUpper=str(ratio / (1 - Q(bound, f.S))) if bound < 0 else None,
            )
        )
        if not todo:
            lo = min(Q(p["divLower"]) for p in pieces)
            hi = max(Q(p["divUpper"]) for p in pieces)
            ml = exp_bounds(lo)[0] if abs(lo) <= 256 else None
            mh = exp_bounds(hi)[1] if abs(hi) <= 256 else None
            return dict(
                periodBounds=[
                    str(min(Q(p["physicalPeriod"][0]) for p in pieces)),
                    str(max(Q(p["physicalPeriod"][1]) for p in pieces)),
                ],
                multiplierLower=str(ml) if ml else None,
                floquetLog=[str(lo), str(hi)],
                status="interval shooting · Python arithmetic",
                endpoints=f.bounds([a, b]),
                cover=pieces,
                stability="attracting"
                if all(Q(p["divUpper"]) < 0 for p in pieces)
                else "repelling"
                if lo > 0
                else "unresolved",
                period="minimal"
                if all(p["halfPeriodExcluded"] for p in pieces)
                else "return time, possibly a multiple",
                multiplierUpper=str(mh)
                if mh
                else str(max(1 / (1 - Q(p["divUpper"])) for p in pieces))
                if all(Q(p["divUpper"]) < 0 for p in pieces)
                else None,
                uniqueness="unique in shooting bracket"
                if all(p["slopeUpper"] and Q(p["slopeUpper"]) < 1 for p in pieces)
                else "unresolved",
            )
    raise ValueError("incomplete section cover")


def variational(d):
    """Append the columns of Y' = DF(x)Y, Y(0)=I, to the state vector."""
    n = len(d["field"])
    require(
        n in (1, 2) and len(d["initial"]) == n,
        "one or two states for the augmented flow",
    )
    field = [[term + [0] * (n * n) for term in row] for row in d["field"]]
    initial = d["initial"][:]
    for j in range(n):
        for i, row in enumerate(d["field"]):
            out = []
            for powers, c in poly(row, n).items():
                for k, m in enumerate(powers):
                    if m and c:
                        e = list(powers) + [0] * (n * n)
                        e[k] -= 1
                        e[n + j * n + k] = 1
                        out.append([str(c * m), *e])
            field.append(out or [["0"] + [0] * (n + n * n)])
            initial.append(str(int(i == j)))
    r = integrate(dict(d, schema="leancap.flow/2", field=field, initial=initial))
    r["jacobian"] = [
        r["path"][-1]["box"][n + j * n : n + (j + 1) * n] for j in range(n)
    ]
    r["layout"] = "state followed by columns of the fundamental matrix"
    return r


def refine(d):
    """Restart at increased order, step count and precision until target endpoint width."""
    require(
        set(d) == {"schema", "flow", "width"} and q(d["width"]) > 0,
        "positive target width",
    )
    f = d["flow"]
    attempts = []
    for _ in range(5):
        note = {k: f[k] for k in ("order", "bits", "steps")}
        attempts.append(note)
        try:
            result = integrate(f)
            width = max(Q(b) - Q(a) for a, b in result["path"][-1]["box"])
            note["width"] = str(width)
            if width <= q(d["width"]):
                return dict(result, attempts=attempts)
        except ValueError as exc:
            note["reason"] = str(exc)
        g = dict(
            f,
            bits=min(256, f["bits"] + 32),
            order=min(18, f["order"] + 2),
            steps=min(512, 2 * f["steps"]),
        )
        if f == g:
            break
        f = g
    raise ValueError("unresolved endpoint target: " + str(attempts))
