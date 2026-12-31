"""Pair interactive workloads on identical models in alternating order."""

from benchmarks import alpha3
from studio import research
from studio.exchange import extract
from time import perf_counter_ns
from statistics import median


def main():
    model = extract(research.load_example("source"))
    cases = [
        (dict(model, steps=2000), "B"),
        (
            dict(
                model, rhs=["a*x-y", "x+a*y+x^3"], parameters={"a": "-1/2"}, steps=2000
            ),
            "a",
        ),
    ]
    for op in ("explore", "sweep"):
        old, new = [getattr(m, op) for m in [alpha3, research]]
        times = [[], []]
        for i in range(14):
            d, k = cases[i % 2]
            if op == "sweep":
                d = dict(model=d, parameter=k, interval=["0", "3"])
            vals = []
            for j in ((i // 2) % 2, 1 - (i // 2) % 2):
                start = perf_counter_ns()
                vals.append((old, new)[j](d))
                times[j].append((perf_counter_ns() - start) / 1e6)
            assert vals[0] == vals[1], op
        a, b = map(median, times)
        print("BETA paired", op, 14, "old/new ms", a, b, "ratio", a / b)


if __name__ == "__main__":
    main()
