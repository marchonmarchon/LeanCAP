# Testing exact counts without rational critical coordinates

Activate the installed virtual environment. Use fresh filenames for all outputs.

    leancap trace examples120/mixed.json --charts 1 --step 0.02 -o mine.json
    leancap count-path mine.json --model examples120/mixed.json -o Mine.lean
    cmp Mine.lean examples120/Mixed.lean

The two equations are A + B = 0 and A − B = 0, where A = y − x² and B = xy − 10⁻⁶x + 16p. Adding and subtracting them gives y = x² and p = (10⁻⁶x − x³)/16. Its critical coordinates are ±1/(1000√3). Both are inside the same verified chart. The model lift.json supplies A and B separately, and tests invariance under this change of equations. These are two presentations of one mathematical benchmark.

## Reference values

| Input | Parameter graph | Verified count |
|---|---|---|
| examples11/cubic | (x − x³)/16 | 2 |
| examples120/lift | (10⁻⁶x − x³)/16 | 2 |
| examples120/mixed | Same after eliminating y | 2 |
| examples120/quartic | x⁴ − x²/5000 + x/10⁷ | 3 |
| rc/rational | 2/3 − x² with y = −x | 1 |

The quartic derivative is 4x³ − x/2500 + 10⁻⁷. With u = 1000x the root equation becomes u³ − 100u + 25 = 0. Its only possible rational roots are the positive or negative divisors of 25. None satisfies the equation. Three disjoint intervals with opposite endpoint signs prove that it has three real roots.

## Reading a proof

Read original and graphExact first. The latter proves an equivalence for every point of the ambient real space. The first coordinate of path t is t, so the parametrization is injective. The lemmas slope, curvature and simple prove derivative identities and nonzero curvature at each critical point. The theorem critical uses the general critical_of_turn lemma and the verified normalized border. It works even if the witness pivot is a different coordinate. The theorem exactCount exhibits a finite set of critical coordinates, proves the exact derivative-zero equivalence on the real line, and supplies region membership and a geometric turn at each one.

The method needs enough verified points to reach the degree bound. If a chart stops before the second turn, it usually cannot close this argument. A failure to count gives no information about how many points are missing. Ordinary check-path is still available. The earlier rational factorization method can separately prove membership and exclusion for individual rational roots.

## Reproduction on another machine

From a new source extraction with Lean 4.28.0, Python 3.12 and the usual Lake prerequisites, run

    sha256sum -c SHA256SUMS
    bash install.sh
    bash test120.sh 2>&1 | tee reproduction.log
    test "${PIPESTATUS[0]}" -eq 0

The script regenerates the JSON data, checks them with an independent standard-library program, exercises missing-witness controls and runs the CLI from a separate working directory. It compares regenerated Lean sources to the fixtures and checks the reported counts. The independent arithmetic cross-check uses hand-specified polynomials and exact rational sign tests. Its finite equation samples and midpoint containment checks are diagnostics. Lean verifies the full statements. Record the archive hash, CPU, RAM, OS, Lean version, complete log and exit status. Report failures as well as successful runs. No account, external upload or communication is needed.
