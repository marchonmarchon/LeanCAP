# Public contract for the 1.2 series

The compatibility target is the surface in rc/contract.json, rc/public.expected and this document. The 1.2.1 verification commands require an explicit model. Existing v1 input schemas are unchanged. Introduce incompatible JSON changes under a new schema and incompatible library changes under a new major version. Document any breaking change in the release notes and provide migration instructions.

## Command lines

Run leancap --version for the release identifier. Use --help after a subcommand. MODEL and CERT are input filenames. OUT must be a new path.

| Command | Effect |
| --- | --- |
| discover MODEL -o OUT | Write a fold candidate |
| inspect CERT | Inspect a fold and run arithmetic checks |
| export CERT -o OUT | Emit a Lean fold module |
| verify CERT --model MODEL [--json] | Check and replay a fold proof |
| trace MODEL -o OUT | Write an atlas candidate |
| inspect-path CERT | Report atlas diagnostics |
| export-path CERT -o OUT | Emit a Lean atlas module |
| check-path CERT --model MODEL [--json] | Check and replay a connected branch and its reported folds |
| count-path CERT --model MODEL [--json] [-o OUT] | Replay the atlas and prove an exact critical point count for supported polynomial graphs. Optionally save the proof. |

For commands on CERT, pass --model MODEL to compare with an independent input. For trace, --charts defaults to 5, --step to 0.02, --direction to 1 (or use -1), and --retries to 19 step halvings. Exit 0 signals command success. Only verify, check-path and count-path establish a Lean replay. Exit 1 signals failure. Exit 2 can indicate CLI misuse or a partial atlas. Check the diagnostic and the stop field. A prefix still requires check-path. Never interpret missing folds as certified absence.

## Data and proofs

The model and fold grammars are in MODEL.md. CONTINUATION.md specifies atlas semantics. See rc/rational*.json for complete examples. Preserve field sets in rc/contract.json. Coordinates are ordered, the pivot is zero-based and the integer scale is 2^256. Review original and sameZeros in emitted source. The public Lean imports are LeanCAP.Engine and LeanCAP.Atlas. The 11 declarations in rc/Public.lean have the signatures in rc/public.expected. CI compares those signatures under the pinned toolchain and compiles downstream examples.

Generated fold proofs expose LeanCAP.Input.M<model digest>.fold. A path exposes LeanCAP.Run.R<certificate digest>.branch and isolated0, isolated1, etc. Import only one standalone fold export per model namespace in an environment. Search trajectories, choice of pivot, temporary names, whitespace, Python internals, helper lemmas, human diagnostics and dedicated historical benchmarks are outside the stable API. Golden file comparisons enforce reproducibility for this revision.

## Migration from v0.11

No model or certificate conversion is required. Use the local launcher or activate the environment in place of calling the script through a system Python. Preserve the committed Lake manifest. Running lake update changes dependency resolution. Versions 1.1 and 1.2 add GridMaximum and GraphCount to the original 90 modules. See RELEASE.md for the diagnostics and counting contract.

## Verification output in 1.2.1

Supply the independently archived input via --model. The CLI compares the parsed model, including its seed, by canonical SHA-256 digest. This checks consistency. A copied model, a mistaken transcription and an incorrect exporter all still require human scrutiny. Compare the emitted original equations and coordinate order with the primary source.

With --json the three verification commands write a single leancap.verification/1 object on stdout and send diagnostics to stderr. Argument parsing failures can precede reporting. Treat malformed, absent or failed reports as unverified. Require exit 0 for a completed request. Exit 2 with verified true and chart_request_complete false certifies only the returned prefix.

* model_bound records successful matching and preliminary validation. Check verified for completed proof checks. Digests identify canonical objects, not raw bytes.
* local_folds counts checked local boxes. branch_verified records connected chart verification. Neither property establishes a count.
* exact_count is null without a count proof. Zero is a proved count only with count_scope chart_union and fold_completeness exact_on_chart_union. An exact count may exceed local_folds. The theorem field names the fold or branch entry point.
* requested_charts and verified_charts describe the request. repeated_charts detects identical chart objects only. Endpoint coverage stays unknown and traversal_complete stays null even for a completed chart request.
* inspect uses state[i](name), tangent[i](name) and parameter(name) in certificate order. Displayed decimal approximations carry no proof status.

## Added in 1.3.0

`leancap classify INPUT [--emit NEW.lean] [--preview]` accepts the two exact schemas described in [GLOBAL.md](GLOBAL.md). Default success means the generated theorem was checked and replayed. Preview returns status unverified. A nonzero exit supplies no positive result. Counts for the Stommel family use all real states. Piecewise counts cover only the declared closed interval at the requested level. Existing verification and continuation commands are unchanged.

## Added in 1.4.0

The classify command also accepts leancap.planar/1. The two required fields are schema and equations. The optional box restricts both states to closed intervals. See [PLANAR.md](PLANAR.md) for exact input, scope and failure cases.

## Added in 1.5.0

The command `leancap spectrum INPUT [--emit NEW.lean] [--preview]` uses leancap.spectrum/1. See [SPECTRUM.md](SPECTRUM.md) for matrix conventions and the difference between Stable, Quiet and Growing. Prior model formats and commands remain available.

## Added in 1.6.0

The spectrum command accepts leancap.enclose/1, leancap.normal/1 and leancap.cubic-box/1. The command `leancap batch INPUT_DIRECTORY NEW_DIRECTORY` verifies a directory of spectrum-compatible JSON files. [ENGINE160.md](ENGINE160.md) defines limits, guarantees and output. Existing spectrum inputs are unchanged.

In leancap.enclose/1, optional boolean exact requests the polynomial for the set of nominal eigenvalues. Its coefficients are rational strings in descending degree order. This has no effect on the scope of the entrywise perturbation bound.
