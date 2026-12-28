# Local verification ledger

The version 1.2 changes are based on the v1.1.0 source archive with SHA-256 cfffe2584274a318b95fcc1a3910358f102d182722e7d646a74b74e5933a9aa5. The software version is local. No hosted job is asserted here.

| Record | Scope |
|---|---|
| graph-replay.log | Replay of the new GraphCount module in a Lean environment without that module preloaded |
| axioms.log | All loaded LeanCAP theorem entries in 92 modules and the union of their transitive axioms |
| cubic, quartic, mixed, lift, rational logs | Individual count-path runs, generated theorem dependency checks and Lean kernel replays |
| arithmetic.log | Standard-library sign brackets and independent analytic models for ten points across five input files |
| preflight.log | Schema checks, project inventory, regenerated sources, rejected partial lists, and object comparisons |
| install.log | Clean engine build with the locked wheels and cached Mathlib. The 26 Lean sources were rebuilt, including GraphCount. |
| reproduction.log | Fresh CLI invoked outside the source directory on the coupled mixed case |

The full historical suite was not rebuilt. The object inventory used the original 91 matching Lean objects plus the new module. The engine rebuild in a separate folder used the same pinned Lean toolchain and dependency caches. The final Python generator and generated-module audit were synchronized to that folder before the reproduction run. The v1.2 logs cover the component runs. The combined CI workflow is included for a separate hosted run. Unused tactic warnings in generated source are visible in the logs. All successful replay records use Lean’s kernel. Neither this exercise nor the rational arithmetic checks constitute replication by a third party.

The fixture count is not a count of independent models. The mixed and lifted equations represent the same solution graph. To repeat on another host see examples120/README.md. Prior release logs in the sibling v110 directory and the earlier manuscript remain historical.
