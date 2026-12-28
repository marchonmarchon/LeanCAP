# LeanCAP release plan through 1.0

## Definition of done

A researcher supplies a finite-dimensional, one-parameter system in the supported expression language, a starting approximation, and continuation limits. One command searches for witnesses. A second command replays them offline against pinned dependencies. The output identifies the exact system, boxes, fold conditions, covered branch segments, and any unresolved gaps. A Lean theorem exposes the result for reuse. A failed search leaves the mathematics undecided.

Start with integer and rational constants, variables, sums, products, and exponentials on checked domains. Support regular branches and simple folds. Keep the existing abstract Banach-space API. Defer continuum error estimates, infinite tails, Hopf points, cusps, branch switching at multiple kernels, and global bifurcation diagrams.

## Baseline at 0.6

Lean proves the local 16-interior-node Dirichlet Bratu fold by shooting. The generic sparse derivative evaluator is separately proved. An independent integer interval checker verifies a full 33-variable augmented system outside Lean. Its Jacobian is sparse, its approximate inverse dense. The 8, 32 and 64-node runs are Python evidence only. The release sequence closes these gaps in dependency order.

## 0.7 — General full-system certification

1. Specify a typed square system, rational or dyadic center, positive radius, approximate inverse and normalized kernel constraint. Make dimensions and variable order explicit. Bind the witness to a Lean expression for the intended equations.
2. Prove bounds for sparse matrix products, residuals and maximum row sums. Prove that Y + Qr < r and Q < 1 give a unique zero on the closed box, including the step from preconditioned fixed point to original zero.
3. Apply this to (F, DₓF v, ℓ(v) − 1). Prove the bridge from a regular augmented zero to one-dimensional kernel, parameter transversality and quadratic nondegeneracy. Expose the fold conclusion in the existing theory.
4. First replay a two-variable example, then import the 33-variable Bratu witness. Generate interval bounds inside Lean or check supplied bounds against the expressions. Never accept estimates as hypotheses in the benchmark.

**Ship when** the full 16-node theorem follows from the generic verifier without shooting or symmetry. Show its local first-node and parameter bounds agree with the shooting result. Reject a wrong normalization, incorrect derivative and underestimated bound. Publish the dependency trace. A dense preconditioner is acceptable here.

## 0.8 — Validated continuation through a fold

- Build on Run, Tube and the adaptive acceptance proofs. Generate pseudo-arclength charts, tangent orientation and step changes from a seed. Validate each chart over its entire parameter interval.
- Certify adjacent charts refer to the same solution via overlap and uniqueness. Connect the fold box to the same branch. Prove the parameter derivative has opposite signs on regular segments on either side. Use curvature or uniqueness to rule out extra turns wherever an exact count is claimed.
- Preserve the verified prefix on failure and report the first uncovered interval.

**Ship when** a generated cubic chain covers both folds and a full-grid Bratu chain covers points on both sides of the certified turn. Delete a middle chart and break an orientation check. Both must prevent a complete-coverage claim. No hand-authored chart bounds or analytic branch formulas in the generated tests.

## 0.9 — Portability and measured scale

- Have a second model author use the same input format for a coupled nonlinear problem with no scalar shooting shortcut. Suggested target is a two-dimensional Dirichlet Bratu grid for sparse performance plus a coupled polynomial reaction-diffusion example for model diversity. Establish a plausible simple fold numerically before investing in the latter.
- Profile search, witness size, Lean elaboration, replay time and peak memory separately. Compare 8, 16 and 32 interior nodes on a documented machine. Record failures and include 64 as a stretch target.
- If dense products dominate, verify factored or block preconditioner application and bound its defect. If kernel reduction dominates, split arithmetic into reusable checked chunks. Keep exact fallback checks.

**Ship when** Lean replays a 32-node certificate and a second, non-Bratu coupled model through the public interface with no new model-specific soundness lemma. Publish timings, machine details and exact commands. If 32 nodes stalls, publish a smaller preview with the limitation documented and keep the scale milestone open.

## 1.0-rc1 — External reproduction

Freeze the schema, public Lean imports and command interface. Provide a minimal tutorial, a new-model walkthrough, explicit theorem statements and a migration guide. Pin dependencies and run clean CI. Separate discovery from replay so witnesses can be checked without the search stack. Maintain a corpus of malformed, singular and out-of-domain cases. Ask an independent user to reproduce an example and encode a fresh model. Record every undocumented step and fix it.

**Ship when** clean replay, dependency audits, mutation tests and the outside reproduction pass. Require manual review of the equation translation or prove it correct. Mark the remaining trust boundary in generated output.

## 1.0 — Stable finite-dimensional release

Publish an immutable source archive, versioned schema, examples, checksums, benchmark table, verification logs and citation metadata. Repeat the release-candidate tests on the exact release revision. Document resource limits, local versus global scope, and what is trusted. Treat a changed theorem statement, unsupported axiom, unverified chart gap or mismatch between input and generated equations as a release blocker.

**Success criterion** A researcher can cite and import a specific verified fold and connected branch segment for a new supported model without modifying LeanCAP internals.

## Priority if time is limited

Protect 0.7 first. It is useful independently and can support a methods paper after external reproduction and a prior-art comparison. Protect the chart-gluing proof next. Cut plotting, extra nonlinearities, very large grids and new bifurcation types before reducing mathematical guarantees. Schedule by passing these tests rather than promising calendar dates.
