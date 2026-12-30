# Counting equilibria of two polynomial equations

LeanCAP 1.4 accepts two simultaneous polynomial equations. The output counts distinct ordered real pairs. Both equations must be zero at the same point. Leaving out the box asks for all real solutions, including negative coordinates. A closed box keeps only the solutions in the specified ranges.

## A competition model

Let x and y be two population densities. At equilibrium the rates of change are both zero.

    x(1 − x − y/2) = 0
    y(1 − y − x/2) = 0

If x vanishes, y is 0 or 1. If y vanishes, x is 0 or 1. This gives three distinct boundary points because both lists contain (0,0). When both populations are positive, the two remaining linear equations give (2/3,2/3).

    leancap classify examples140/competition.json --emit AllPairs.lean
    leancap classify examples140/coexistence.json --emit Coexistence.lean

Expect 4 and 1. The second input imposes 1/10 ≤ x,y ≤ 1. It includes the coexistence equilibrium and excludes the three points with a zero population. The count alone says nothing about dynamical stability or the model's agreement with observed populations.

## Input

```json
{
  "schema": "leancap.planar/1",
  "equations": [
    [["1",1,0],["-1",2,0],["-1/2",1,1]],
    [["1",0,1],["-1",0,2],["-1/2",1,1]]
  ],
  "box": ["1/10","1","1/10","1"]
}
```

Each triple [c,i,j] means c times x^i times y^j. A row sums its triples. The optional box is [xmin,xmax,ymin,ymax]. Endpoints are included. Specify coefficients and bounds as signed integer or fraction strings, with positive denominators. Use at most 12 digits per component. Exponents are nonnegative JSON integers. Each row can have up to 15 terms of total degree at most four. Supply exact constants at a fixed parameter value.

The CLI rejects duplicate keys, floating-point coefficients, unsupported shapes and reversed boxes. Search can fail even for a valid finite system. A failure leaves the count unresolved. The optional --preview mode skips Lean.

## Why the proof needs a projection

Two points can have the same x value. The competition example has two at x=0. LeanCAP searches for a coordinate t=x+s y and a polynomial h with y=h(t) on every solution. For competition it chooses s=−2. The four projected coordinates are −2, −2/3, 0 and 1.

For a candidate polynomial g, the generated proof establishes both directions.

1. Polynomial combinations of the two input equations imply g(t)=0 and y=h(t). This checks that elimination loses no points.
2. Substituting x=t−s h(t) and y=h(t) makes both original polynomials multiples of g(t). This excludes spurious roots.
3. Projecting a reconstructed point returns t. Distinct roots therefore give distinct points.
4. Beyond a proposed bound B, expansions of g(B+u) and g(−B−u) for u>0 prove absence of roots on both tails. The interval count then covers the real line.
5. For a requested box, polynomial sign checks on subintervals and exact checks at their endpoints verify membership of the reconstructed point. Only admissible roots contribute to the count.

Lean checks the identities and cardinalities. The Python Gröbner basis and Sturm searches propose certificates. A successful default command reports lean-replayed. In the emitted source, compare model, region when present, and GlobalCheck.result to the intended research question. The input translation, executable environment and presentation of JSON remain external to Lean.

## Reading results and limits

The field count refers to ordered pairs. search_intervals refers to the projected t coordinate using projection_y_coefficient. Equal endpoints denote exact values, other endpoints describe open intervals. projection_bound is the scalar tail cutoff. The final theorem proves the count. The reported search intervals are diagnostics.

The implementation tries s in 0, ±1, ±2, ±3, ±4. It needs a single-valued polynomial reconstruction in this coordinate, an eliminant of degree at most six, a reconstruction of degree at most five, and forward identities within degree nine. Coefficient growth, sign checks near box boundaries, subdivision depth and Lean resource limits can also stop a proof. A curve of solutions and some singular isolated systems are outside this method. The command does not establish a parameter diagram, count multiplicities or certify bifurcations.

## More examples and tests

| Input in examples140 | Expected count | Purpose |
|---|---:|---|
| intersection.json | 2 | Unit circle and diagonal |
| quadrant.json | 1 | Same equations in the first quadrant of the unit square |
| repeated.json | 1 | Repeated scalar root |
| boundary.json | 1 | Closed box consisting of a single point |
| empty.json | 0 | No real solution |

After installation run `lake env python test140.py --lean` with the virtual environment active. The tests include inconsistent equations, a four-point grid, 24 seeded checks against direct enumeration and invalid proofs with altered counts, equations and regions.
