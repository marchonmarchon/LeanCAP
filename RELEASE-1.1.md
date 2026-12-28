# LeanCAP 1.1.0

Dedicated to Mosche and Mitzie.

## What changed

A v1.0.0 trace could report zero candidates on a single chart containing two simple turns. The historical certificate is preserved in examples110/hidden.path.json. Its connectedness proof remains valid. Repeating that trace with 1.1 finds both points on exactly the same chart. The proof exported in examples110/Count.lean checks the graph equation and proves that exactly two different state coordinates in the chart union have zero parameter derivative, both with nonzero second derivative.

The new count-path command checks an independent count. It does not assume that the attached list is complete. The two quantities can legitimately differ. For instance, count-path applied to the historical empty list still analyzes the entire graph. Each pair of listed boxes now gets a Lean proof that their projections cannot describe the same state-parameter point. The atlas audit checks the expected namespace, indices and proof names during CLI verification.

## Counting contract

For one state x and parameter p, the cleared equation must reduce to A(x) + b p = 0 with b a nonzero rational constant. The candidate curve is g = −A/b. Trace supplements tangent sampling for degrees 2 through 32. SymPy isolates real roots of the derivative and supplies additional Newton seeds for simple roots. This is a search heuristic. Untested seed failures do not enter the legacy sample-gap list.

The independent count command targets degrees 1 through 12 whose derivative factors entirely into distinct rational linear factors times a nonzero constant. A nonzero constant derivative qualifies. This restricted case permits an exact global factorization proof instead of relying on a subdivision tolerance. For every critical coordinate the generator proposes membership in one chart or exclusion from every chart, including phase and closed-box boundaries. Lean checks the graph equation, both derivatives, factorization, membership or exclusion, finite cardinality and nonzero curvature. A shared endpoint is counted once. The proof concerns the specified union, including its endpoints. It does not prove traversal beyond it, or ODE stability.

For unsupported cases the command fails with an unresolved diagnostic and exit code 1. Use check-path to verify the connected union and supplied local witnesses independently. No claim of completeness applies to arbitrary systems, transcendental models, nonsplit derivatives, repeated roots or degenerate cases. The existing eight-chart cubic with irrational roots remains a local-witness example. The JSON parser, translation into source text and search remain outside Lean. Review the generated original and graphExact against the intended equations.

## Additional mathematical result

LeanCAP.Scale.GridMaximum.top proves the strict maximum comparison for each nonempty uniform Dirichlet grid, conditional on an equilibrium at positive parameter and a strictly positive null vector. The proof uses the discrete Green identity and strict convexity. The equations lemma obtains both equations directly from the augmented system. The unconditional maximum32 instance uses the existing B32.fold witness to give a unique global parameter maximizer among all 32-node solutions in the open parameter interval (3.51215155227051274976275, 3.51215155227051274976276). No limit to the continuum is taken. Existence on arbitrary grids remains a separate problem.

## Interpretation and migration

The eight original commands, data field sets and public Lean signatures remain. The ninth command needs the locked Python dependencies. Malformed stop records and invalid unresolved sample indices now fail. A stop record must have an integer index equal to the obtained chart count and a nonempty reason string. Unresolved diagnostics list missing outer endpoints in lo, hi order followed by strictly increasing zero-based gap indices among available samples. Repeated charts produce a warning. Search history and endpoint progress remain unproved even when metadata passes. The nilpotent example has a geometric fold and a double zero eigenvalue. Do not infer dynamical stability, hysteresis or a generic ODE saddle-node from TurnAt.

## Reproduction

After installation run bash test110.sh for new examples, bash rc/reproduce.sh for the original downstream example, and the full verify.sh invocation in README.md for historical modules. AuditAll.lean checks the transitive axiom union across the library. ReplayGrid.lean checks the new module in a fresh Lean environment. The 25-module default build supports counting. Build the full library for the Bratu theorem. To reproduce the ZIP run python3 rc/package.py ../copy.zip. Checksums are relative to the extracted LeanCAP directory.

The manuscript, performance data and verification.txt describe earlier versions. The new audit evidence is in evidence/v110. No hosted CI status or public release for 1.1 is implied. The software is covered by Apache 2.0 with the exclusions in NOTICE.
