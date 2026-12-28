# Exact counts on polynomial graphs

Run from the installed project root with the virtual environment activated. Use fresh output paths.

    leancap trace examples110/hidden.json --charts 1 --step 0.02 -o two.json
    leancap count-path two.json --model examples110/hidden.json -o Two.lean
    leancap check-path examples110/hidden.path.json --model examples110/hidden.json

For t = x − 0.006 the equation is p = t³ − 0.000003t. The two critical points are (0.005, 0.000000002) and (0.007, −0.000000002). The first two commands regenerate and prove both turns. The third checks the original 1.0 chart without attachments. Its successful check has no implication of absence. Restored witnesses in restored.json are the independent target for the new automated search.

## Harvesting example

    leancap trace examples110/harvest.json --charts 3 --step 0.02 -o iris.json
    leancap count-path iris.json --model examples110/harvest.json -o Iris.lean

The reference is MIT OpenCourseWare, ES.1803 Spring 2024, [Topic 12, §12.8.1](https://ocw.mit.edu/courses/es-1803-differential-equations-spring-2024/mites_1803_s24_topic12.pdf). For constant harvesting the equilibrium equation is h = x(3−x) = 9/4 − (x−3/2)². The three charts should contain exactly one critical point at (3/2, 9/4). This is an analytic regression benchmark. It is not evidence of a new population dynamics discovery.

## Other cases

Use one chart with one.json and none.json to compare two pieces of the same parabola. The first contains its vertex. The second excludes it. The graph in linear.json has no critical points anywhere. For the nilpotent model use verify on nilpotent.fold.json. See RELEASE.md for assumptions and exact theorem scope.

The three.json quartic is p = x⁴ − x²/20000. Its three critical coordinates are −1/200, 0 and 1/200. The outer two have the same parameter. This distinguishes counting points on the graph from counting parameter values.
