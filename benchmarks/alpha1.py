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

    def point(self, v):
        z = v * self.S
        return z // 1, -(-z // 1)

    def times(self, a, b):
        x, y = a
        u, v = b
        p = (x * u, x * v, y * u, y * v)
        return min(p) // self.S, -(-max(p) // self.S)

    def coeff(self, initial, degree):
        # Lazily share monomial jets across all coordinates.
        jets = [[v] for v in initial]
        cache = {(): [(self.S, self.S)] + [(0, 0)] * degree}

        def term(idx, k):
            if len(idx) == 1:
                return jets[idx[0]][k]
            row = cache.setdefault(idx, [])
            while len(row) <= k:
                m = len(row)
                l = h = 0
                for j in range(m + 1):
                    a, b = self.times(jets[idx[0]][j], term(idx[1:], m - j))
                    l += a
                    h += b
                row.append((l, h))
            return row[k]

        for k in range(degree):
            for row, jet in zip(self.rows, jets):
                l = h = 0
                for c, idx in row:
                    a, b = self.times(c, term(idx, k))
                    l += a
                    h += b
                jet.append((l // (k + 1), -(-h // (k + 1))))
        return jets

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
                for c, idx in row:
                    if j not in idx:
                        continue
                    seq = list(idx)
                    seq.remove(j)
                    for m in seq:
                        c = self.times(c, box[m])
                    dl += idx.count(j) * c[0]
                    dh += idx.count(j) * c[1]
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


