# Validated continuation

## Data and algorithm

The leancap.atlas/1 JSON object embeds a leancap.model/1 input and its SHA-256 fingerprint, ordered charts, seams, fold certificates, the requested number of charts, the stopping reason and unresolved sample indices. Use the independent --model argument to compare against the intended file. As in v0.10, the JSON parser and renderer are outside the Lean kernel. Review original, coordinate order and parameter scaling in the exported source. Each row of the integer-coefficient model is proved to be a strictly positive multiple of the directly rendered expression.

The predictor computes a tangent in the nullspace of the rectangular derivative by signed maximal minors, normalizes it in Euclidean norm, and orients it consistently with the preceding tangent. Initially it uses the largest state component, falling back to the parameter direction for a vertical parameter axis. The initial point is corrected in an affine hyperplane through the seed. Newton correction on later steps uses the hyperplane through the predicted point. The next chart normal is rounded from 1024 times its corrected unit tangent. The hyperplane scalar therefore has different units from physical distance.

Each proposed chart stores the normal w, a dyadic interval [lo,hi], a center, a positive radius, and a dense approximate inverse. Normals are integers. Other numerical entries have denominator 2^256. Starting with a chart width proportional to the step size h, search proposes radius 3h, halves h after each failure (20 attempts by default, configurable via --retries), and regrows by 9/8 up to the requested maximum. It checks the complete interval. A narrow auxiliary chart at a corrected intermediate point must fit in both adjoining boxes with its projected phases strictly interior. A failed seam causes a retry. A failure after the retry budget leaves earlier accepted charts intact.

## Proof obligations

For the scaled equations F and hyperplane w, let G(x) = (F(x), w·x). For every s in the chart interval, the contraction proof gives one solution of G(x) = (0,s) in the box. The preconditioned residual is at most r/4 and the maximum absolute derivative defect row sum is at most 1/2. LeanCAP.Atlas.traces identifies the entire chart solution set with a continuous injective image. LeanCAP.Atlas.seam uses the auxiliary solution to prove a nonempty intersection. LeanCAP.Atlas.step joins the sets inductively. The exported branch theorem proves connectivity and the original equations on the union.

Discovery samples the first and last section endpoints and the corrected centers. Opposite signs of oriented parameter tangents, or an exact sample zero, trigger the augmented Newton solve. Each accepted fold needs its own verified contraction, a normalization and an interior projected box. LeanCAP.Atlas.isolate proves membership in the connected set and equality to a local section value. Its uniqueness applies to the normalized augmented equation in that box. Orientation, sample ordering, search diagnostics and completeness of the list of folds are not certified theorems. In particular, two turns between samples can go undetected.

Version 1.1 adds a polynomial root search and a separate exact counting mode. See RELEASE.md for the restrictions and examples110 for tests. A valid atlas can retrace earlier sections. Repetition warnings do not certify forward progress.

Version 1.2 extends this command to polynomial graphs with enough verified turns to reach the derivative degree bound. See examples120 and RELEASE.md.

## Examples

For the coupled model from v0.10, start at (−0.6, 0.4, −0.7). The two equations are x + (y²+1)/2 = 0 and exp(x) + y(1+x) + p = 0. The candidate center moves from y ≈ 0.4064 to y ≈ 0.4795 across five rotating charts. An independent rational check in test11.py eliminates x and checks the parameter derivative sign on a narrow bracket inside the new box.

    python3 leancap trace examples10/coupled.json --charts 5 --step 0.02 -o coupled.json

The cubic input is x³ − x + 16p = 0. Its physical parameter is 16p. The chosen scaling reduces the variation in the bordered Jacobian. Eight main charts cover both turns. The two isolated points are independently checked against x = ±1/√3 and p = ±1/√1728 with matching signs. The automatic search receives neither the coordinates nor the derivative formula.

    python3 leancap trace examples11/cubic.json --charts 8 --step 0.19 -o cubic.json

## Reproduction and limits

Run python3 -S test11.py to recheck the integer enclosures, independent rational comparisons and mutation cases without external Python dependencies. Run lake env bash test11.sh for regeneration, both proof replays, and a Lean-only gap rejection. Use python3 adaptive11.py for search tests. The original v0.10 fold verifier remains available. The new continuation route uses dense inverses and signed minors and targets small and moderate systems. The historical large Bratu certificates continue to use their own optimized paths. This release does not claim a new 32-node continuation result.

## Kernel replay measurements

Run lake env python3 -S benchmark11.py after building LeanCAP.Atlas. The benchmark uses the same five main charts and four seam charts of the coupled example. It includes the model translation and chart tests. It excludes stitching, fold proofs, search, imports and the final dependency audit from the replay timer. TimeAtlas.lean measures just Lean's replay operation in a fresh environment with the target absent. The cached variant supplies interval residuals and Jacobian cells as integers, verifies the table against the automatically differentiated expressions and reuses the values in all rows via Atlas.cachedTest.

| Method | Compilation (one run) | Replay 1 | Replay 2 | Median replay | Source bytes |
|---|---:|---:|---:|---:|---:|
| Direct | 20.138 s | 25.815 s | 23.115 s | 24.465 s | 13,717 |
| Checked table | 27.005 s | 7.702 s | 13.025 s | 10.364 s | 29,738 |

Replay was 2.36× faster by the ratio of medians. The generated code was larger and compilation took 6.867 seconds longer. Samples ran in direct, cached, cached, direct order on a shared Linux x86-64 host using Lean 4.28.0 with one worker. There were only two samples per method and other jobs overlapped. These results support a replay optimization for this input. They do not measure an end-to-end speedup or imply a speedup at other dimensions.

## Boundary test

The additional example boundary.json has t = exp(a) with a near 1.99. Run bash test_prefix11.sh with the built modules on LEAN_PATH. The invocation requests five charts, allows no retries and obtains one valid chart. The proposed second box exceeds the exponential verifier's domain. Verification still proves a connected arc for the accepted chart and returns the documented status 2. The obstruction is a limit of the interval evaluator. The mathematical equation remains regular there.
