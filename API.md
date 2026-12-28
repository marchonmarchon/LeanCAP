# Public contract for the 1.2 series

The compatibility target is the surface in rc/contract.json, rc/public.expected and this document. Keep existing invocations and accepted v1 inputs working. Introduce incompatible JSON changes under a new schema and incompatible library changes under a new major version. Document any breaking change in the release notes and provide migration instructions.

## Command lines

Run leancap --version for the release identifier. Use --help after a subcommand. MODEL and CERT are input filenames. OUT must be a new path.

| Command | Effect |
| --- | --- |
| discover MODEL -o OUT | Write a fold candidate |
| inspect CERT | Inspect a fold and run arithmetic checks |
| export CERT -o OUT | Emit a Lean fold module |
| verify CERT | Check and replay a fold proof |
| trace MODEL -o OUT | Write an atlas candidate |
| inspect-path CERT | Report atlas diagnostics |
| export-path CERT -o OUT | Emit a Lean atlas module |
| check-path CERT | Check and replay a connected branch and its reported folds |
| count-path CERT [-o OUT] | Replay the atlas and prove an exact critical point count for supported polynomial graphs. Optionally save the proof. |

For commands on CERT, pass --model MODEL to compare with an independent input. For trace, --charts defaults to 5, --step to 0.02, --direction to 1 (or use -1), and --retries to 19 step halvings. Exit 0 signals command success. Only verify, check-path and count-path establish a Lean replay. Exit 1 signals failure. Exit 2 can indicate CLI misuse or a partial atlas. Check the diagnostic and the stop field. A prefix still requires check-path. Never interpret missing folds as certified absence.

## Data and proofs

The model and fold grammars are in MODEL.md. CONTINUATION.md specifies atlas semantics. See rc/rational*.json for complete examples. Preserve field sets in rc/contract.json. Coordinates are ordered, the pivot is zero-based and the integer scale is 2^256. Review original and sameZeros in emitted source. The public Lean imports are LeanCAP.Engine and LeanCAP.Atlas. The 11 declarations in rc/Public.lean have the signatures in rc/public.expected. CI compares those signatures under the pinned toolchain and compiles downstream examples.

Generated fold proofs expose LeanCAP.Input.M<model digest>.fold. A path exposes LeanCAP.Run.R<certificate digest>.branch and isolated0, isolated1, etc. Import only one standalone fold export per model namespace in an environment. Search trajectories, choice of pivot, temporary names, whitespace, Python internals, helper lemmas, human diagnostics and dedicated historical benchmarks are outside the stable API. Golden file comparisons enforce reproducibility for this revision.

## Migration from v0.11

No model or certificate conversion is required. Use the local launcher or activate the environment in place of calling the script through a system Python. Preserve the committed Lake manifest. Running lake update changes dependency resolution. Versions 1.1 and 1.2 add GridMaximum and GraphCount to the original 90 modules. See RELEASE.md for the diagnostics and counting contract.
