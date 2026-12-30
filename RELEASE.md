# LeanCAP 1.11.0

Dedicated to Mosche and Mitzie.

## New in 1.11

The [mathematical guide](MATH1110.md) gives runnable examples for periodic orbits, return maps, finite equilibrium counts and nonlinear least-squares reconciliation. It identifies the hypotheses that remain for a general differential equation. Exact integer subdivision accelerates scalar root search.

The [reproducibility study](manuscript/Study1110.md) tracks numerical settings in [100 papers](study1110/papers.csv) and examines two forecast discrepancies in a separate R case study. The paired benchmark covers search time and checks 1,000 inputs against the previous algorithm and SymPy.

## LeanCAP 1.10.0

Dedicated to Mosche and Mitzie.

## Investigations and dynamical certificates in 1.10

Run `leancap investigate investigations1100 reports` after installation. The [guide](MATH1100.md) explains source extraction, automatic generation of reconciliation problems, global counts for coupled polynomial systems, planar crossing and focus tests, and exact periodic trajectories. See the [research manuscript](manuscript/Study1100.md) and [343 recorded comparisons across 105 journal papers](study1100/comparisons.csv). These are static parameter comparisons. The two reduced dynamical cases are separate. Consult the guide for mathematical limits and independent reproduction commands.

## LeanCAP 1.9.0

Dedicated to Mosche and Mitzie.

## Nonlinear certificates in 1.9

Run `leancap certify examples190/cubic.json cubic-evidence` after installation. The [mathematical guide](MATH190.md) covers nonlinear reconciliation with certified cost bounds, scalar interval Newton, triangular equilibrium counts, rational Jordan bases and moving bifurcation families. These procedures have specific domain and proof limits. An inconclusive search gives no exclusion result.

## LeanCAP 1.8.0

Dedicated to Mosche and Mitzie.

The new `leancap reconcile` command checks feasibility, robust boxes, global minimum corrections, identifiability and impossibility on bounded affine problems in up to three real parameters. Includes paired Gray–Scott and chemotaxis examples, closed-half-plane spectral targets for two-by-two matrices and independent rejection tests. See the [guide](https://github.com/marchonmarchon/LeanCAP/blob/v1.8.0/RECONCILE180.md) for assumptions and limitations.

## LeanCAP 1.7.0

Dedicated to Mosche and Mitzie.

Compare paired two- or three-state polynomial models with `leancap audit`. The evidence directory includes nominal equation identities, spectral proofs, input hashes and human-readable and JSON reports. Cubic boxes now handle weak stability and additional growth regimes. Two paired case studies and 23 literature-linked benchmark models are included. See [the audit guide](https://github.com/marchonmarchon/LeanCAP/blob/v1.7.0/AUDIT170.md) for syntax and trust boundaries.

## LeanCAP 1.6.0

Dedicated to Mosche and Mitzie.

This release adds three proof modules, three input schemas and a batch verifier. Its optional exact spectrum proof characterizes the entire set of nominal complex eigenvalues. See [the verification guide](https://github.com/marchonmarchon/LeanCAP/blob/v1.6.0/ENGINE160.md) for the supported families and exact limitations. The prior spectral, classification, continuation and fold commands remain available. A release archive does not imply hosted CI, publication or DOI registration.

## LeanCAP 1.5.0

Dedicated to Mosche and Mitzie.

The new [spectrum command](SPECTRUM.md) verifies polynomial Jacobians and small continuous-time spectral problems. LeanCAP.Spectral proves the closed-half-plane cubic criterion and strict stability tests. LeanCAP.Chemotaxis applies these results to a reaction–diffusion model. This source distribution adds a schema without changing prior formats.

## LeanCAP 1.4.0

Dedicated to Mosche and Mitzie.

New in this source distribution is the planar classification command described in [PLANAR.md](PLANAR.md). The optional closed box filters both coordinates. The theorem refers to the two original polynomials. All prior commands remain available. This document describes the local package and does not assert publication to a registry.

## LeanCAP 1.3.0

Dedicated to Mosche and Mitzie.

This release adds a global equilibrium count theorem for the two-box Stommel family and fixed-level counts on compact piecewise rational graphs. Start with [GLOBAL.md](GLOBAL.md). The library now includes LeanCAP.Classification. Existing fold and atlas interfaces keep their 1.2.1 behavior. Historical numerical measurements and the methods paper refer to earlier versions.

## Earlier releases

## LeanCAP 1.2.1

Dedicated to Mosche and Mitzie.

Breaking CLI change. Append --model MODEL to verify, check-path and count-path. Existing certificates remain valid. Inspection labels distinguish state and tangent coordinates even when a variable is named v_x. Optional --json separates local witnesses, branch verification and scoped counts. See API.md. The Lean library is unchanged.

Run python rc/research.py in the release root after installation for negative tests and the naming regression. For positive replay examples see README.md. Earlier release evidence below belongs to 1.2.0.

## Inherited from 1.2.0

## Exact counting beyond rational roots

The new method uses the verified local turns of an atlas to reach an upper bound on the number of critical coordinates of a polynomial graph. It handles irrational critical coordinates without substituting rounded values into the proof. It also handles coupled polynomial systems when elimination produces such a graph. The nine entry points and three JSON schemas are unchanged. See [the five reproducible cases](examples120/README.md) and [earlier rational mode](RELEASE-1.1.md).

## What the kernel checks

1. The emitted original equations vanish exactly at path(t), with t the first state. The graph and the parameter are polynomial. Lean proves the two implications using the original equations. The numerical solver and elimination code are untrusted. Users still need to compare the generated original expressions with their intended JSON model.
2. A normalized turn at a point of a differentiable solution graph implies that the parameter derivative vanishes. The bordered derivative sends the graph tangent to a vector of the form (0,a) and sends the normalized velocity to (0,1). Injectivity makes the tangent a multiple of this velocity, so its parameter component vanishes. This is GraphCount.critical_of_turn.
3. Verified chart membership and distinct projected enclosures give different first coordinates because the solution graph has a single value at each coordinate. The proof takes the certified witnesses themselves as roots. An exact polynomial identity between the derivative and its derivative excludes zero curvature.
4. GraphCount.exhaust applies Mathlib’s root-count theorem. When the number of distinct certified zeros reaches the degree of the nonzero derivative polynomial, there is no additional real zero. The exported exactCount proves membership of every critical point in the given region and supplies a TurnAt proof for each. Reaching the upper bound is essential.

## Limitations

The new generator supports up to eight states. It tries to solve for the remaining coordinates and then the parameter, in order, using rational linear combinations of polynomial equations and substitution. Each solved coordinate must be polynomial in the first state, with intermediate degree at most 32 and parameter degree 1 through 9. These are implementation limits. A graph may exist even if this search fails. Nor does recognition guarantee that generation finishes within a given time or memory budget.

The derivative must be square-free and the certificate must supply as many distinct turns as its degree. Complex roots, uncovered turns, or a missing attachment can prevent the degree proof. The earlier scalar rational mode remains available for partial graphs up to degree 12. It counts critical coordinates in the union without requiring a complete attached list. The new mode proves a stronger global derivative-zero statement in its supported cases. Neither mode implies that an atlas has visited all regular solutions, traversed a requested distance, or classified dynamics. Non-polynomial systems and general implicit curves are outside this extension. The local branch verifier remains available.

Search uses interval isolation of derivative roots for supplementary numerical seeds. Unsuccessful seeds have no force in the formal proofs. The dependency audit checks the new theorem names, the degree bound and, when the count is positive, the normalized tangent theorem and attached witnesses. A rejection is not a proof of absence.

## Evidence

Run bash test120.sh after installation. The standard-library reference calculation, generator tests and Lean exports are separate checks. The full historical rebuild uses verify.sh. Historical manuscript, timing data and earlier logs remain version-specific. Version 1.2 development evidence is in evidence/v120. A local clean build with cached dependencies is not an independent external reproduction or hosted CI. No public tag, DOI or peer review is implied by this package.
