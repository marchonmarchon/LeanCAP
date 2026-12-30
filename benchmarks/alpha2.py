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
                for j in range((k // 2 + 1) if a == b else k + 1):
                    x, y = mul(left[j], right[k - j])
                    l += x
                    h += y
                    if a == b and 2 * j != k:
                        l += x
                        h += y
                jets[i].append((l, h))
            for i, row in enumerate(self.output):
                l = h = 0
                for c, m in row:
                    v = jets[m][k]
                    if c[0] == c[1] and c[0] % self.S == 0:
                        scale = c[0] >> self.bits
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
            for (l, h), j in zip(box, self.coeff(tube, 1)):
                a, b = self.times((0, step[1]), j[1])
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
        drift = self.coeff(center, 1)
        endpoint = []
        for i, (jet, rem, row) in enumerate(zip(jets, bounds, self.rows)):
            v = rem[-1]
            for l, h in reversed(jet[2:]):
                a, b = self.times(v, step)
                v = l + a, h + b
            a, b = self.times(v, step)
            l, h = drift[i][1]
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


