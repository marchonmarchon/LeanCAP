"""Paired, alternating warm Taylor step benchmark with equality checks."""

from benchmarks.alpha2 import Taylor as Reference
from studio.integrate import Taylor
from fractions import Fraction as Q
from statistics import median
from time import perf_counter_ns
from studio.research import load_example
from random import Random


def main():
    rng = Random(202)
    A = Taylor([[["1", 1]]])
    B = Reference([[["1", 1]]])
    for _ in range(10000):
        x, y = [
            sorted(rng.randrange(-A.S * 2, 2 * A.S) for _ in range(2)) for j in range(2)
        ]
        assert A.times(x, y) == B.times(x, y)
    print("PASS 10000 signed interval products")
    for key in ["strong", "section", "cycle"]:
        d = load_example(key)
        old, new = [C(d["field"], 96, 9) for C in (Reference, Taylor)]
        times = [[], []]
        for i in range(301):
            box = [new.point(Q(rng.randint(-150, 150), 100)) for j in range(2)]
            results = []
            for j in (i % 2, 1 - i % 2):
                eng = (old, new)[j]
                start = perf_counter_ns()
                v = eng.advance(box, Q(1, 128))
                times[j].append((perf_counter_ns() - start) / 1000)
                results.append(v)
            assert results[0] == results[1]
        a, b = map(median, times)
        print("PAIRED", key, 301, "old/new μs", a, b, "ratio", a / b, flush=True)


if __name__ == "__main__":
    main()
