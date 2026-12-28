# Verification record

These are local results for the 1.1 development build under Lean 4.28.0. They are not hosted CI logs. Absolute temporary paths may differ on rerun. No Mathlib or Lean binaries are included.

- axioms.log lists the theorem entries examined by AuditAll.lean. The final line gives the allowed axiom union. This checks loaded declarations. It is separate from kernel replay.
- grid-replay.log covers the newly compiled GridMaximum module. The other 90 library objects for the library audit matched the v1.0.0 object manifest. The existing B32.fold result is an imported dependency. The entire historical suite was not rebuilt for this check.
- hidden, one, none, linear, three and harvest logs cover count-path. The supplied examples include the original chart with no reported turns, the independent recovered witnesses, and the regenerated Lean count proof. Each successful replay uses Lean’s own kernel.
- expected-rejection.log is deliberately a failing compilation. Changing the cardinality from 2 to 1 leaves the goal False. Lean’s diagnostic recovery prints sorryAx for this failed elaboration. No such recovered declaration was accepted or used.
- old-and-nilpotent.log covers an ordinary historical check-path and a geometric turn with a repeated zero eigenvalue.

Run the component tests using test110.sh in an installed checkout. The logs are from the individual development checks. They are not a benchmark. The independent label applies to the analytic references and separate checks of output, not an independent implementation of Lean, an external review, or a proof of the JSON parser.

The old-count run proves the cardinality independently of the empty list. The regressions log includes the theorem census, Audit.lean, continuation examples, skipped seam rejection, partial prefix, and rc/reproduce.sh. Preflight includes an expected unresolved result for the historical irrational-root cubic. The installation log covers the 25 engine modules from a fresh checkout with cached dependencies followed by the hidden-pair test. PASS-clean requires byte equality of the generated Lean source with Count.lean.
