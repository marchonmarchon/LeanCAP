# Numerical settings in dynamical models and sensitivity of a transition forecast

Research report for LeanCAP 1.11.0

## Questions and design

Can a reader trace a numerical step to a published model, then to an implementation? How much can an apparent reporting difference matter? We studied the first question through a purposive sample of 100 open journal articles. We examined the second in a separate forecast example carried forward from the earlier investigation. The studies have different denominators. Neither supports a prevalence estimate for scientific errors.

## Time steps in 100 papers

The [screen](../study1110/screen.py) visited publisher HTML in Nonlinear Processes in Geophysics volumes 31 to 29, then Geoscientific Model Development volume 17 and part of 16. We stopped at the first block reaching at least 162 candidates. Of [518 pages](../study1110/screening.csv), 55 failed the dynamics vocabulary filter and another 299 failed the numerical step screen. From 164 hits we selected one reported model, process, coupling or experimental time step in each of 100 articles after inspecting contexts. Incidental durations, observation intervals and plotting windows alone were insufficient. Selection involved judgment and was exploratory. Seven retained articles came from NPG and 93 from GMD. This heavily favors geoscientific simulation and explicit time units.

The [paper table](../study1110/papers.csv) links each DOI to the publisher. The [locations](../study1110/articles.json) pin normalized paragraphs by SHA-256. A [second parser](../study1110/recheck.py) retrieves the article again, checks the DOI, paragraph digest, time-step wording, value and unit, and regenerates the indicators. This checks transcription and arithmetic. A second human reviewer has not assessed the same choices.

| Step unit | Papers |
| --- | ---: |
| Seconds | 50 |
| Minutes | 31 |
| Hours | 11 |
| Days | 2 |
| Model years | 6 |

Each of the 94 fixed-unit values gives an integer nominal number of steps in 86,400 seconds. For example, [GMD 17, 1175](https://doi.org/10.5194/gmd-17-1175-2024) gives ten for 0.1 days. We kept model years separate. A fixed step of 0.005 years as in [GMD 17, 6227](https://doi.org/10.5194/gmd-17-6227-2024) would give 10,000 steps over 50 years. Actual counts depend on scheduling and adaptation. Divisibility establishes neither stability nor convergence.

Whole-text searches flagged Courant or CFL wording in 17 articles, selected method names in 29, step diagnostics near step wording in 26, and GitHub URLs in 44. A match can occur outside the selected experiment, including in a reference. A missing match can reflect vocabulary or markup.

### Source traceability

We took the first GitHub repository per linked article, yielding 43 distinct repositories. The [static scan](../study1110/mine.py) sampled up to 15 prioritized files per repository at a recorded revision. We found [28 candidate assignments](../study1110/sources.json) in 12 repositories and rechecked the corresponding file hashes and lines. The 60-second literal in the OceanTracker demo90forward.yaml example agrees in magnitude with [NPG 31, 151](https://doi.org/10.5194/npg-31-151-2024). Demonstrations, tests and initializations can be unrelated to the published configuration. No contradiction was established. Resolving these leads requires identifying the run, units, active overrides and component.

The [availability scan](../study1110/archives.py) separately looked for links in paragraphs containing code-related terms. The [rows](../study1110/availability.json) give article ID, paragraph count matching those terms and up to six Zenodo IDs and six GitHub paths. We found Zenodo IDs for 93 papers and GitHub links for 41. We queried up to two Zenodo IDs per paper, deduplicated globally. All 139 records returned file metadata after retrying ten timeouts. The [manifest records](../study1110/archives.json) give first article, record, DOI, type, file count, byte total and SHA-256 of the sorted filename, size and checksum triples, or a retrieval error. We checked metadata only. These links may refer to inputs or dependencies.

## Forecast sensitivity

The [R Journal article](https://doi.org/10.32614/RJ-2022-018) uses column 5 in the bootstrap prediction while the companion R script uses 3. Both use transition column 5 for fitting. We held the fit fixed within version and paired the two forecast calls by random seed. We used the package techprices data, monthly Cholesky factors, six components, 30 NLS iterations, 1,000 bootstrap draws and five seeds. The [refit](../study1110/forecast.R) sources selected functions and replaces a column-naming helper. We used Ubuntu 24.04 with R 4.3.3 and two pinned package revisions. Historical dependencies and the authors' environment remain uncontrolled.

The first forecast agreed exactly between indices within each fit. In 1.1.10 the second-step difference (3 minus 5) ranged from 4.782 to 4.918 for component four and 2.729 to 3.251 for component one. The [paired results](../study1110/forecasts.csv) include all components and the later 1.1.11 comparison. The maximum absolute first-step difference from printed values was 0.1551 for 1.1.10 and 108.37 for 1.1.11. We reproduce dependence on the index. The original numerical fit remains unresolved. These discrepancies preclude attributing the printed forecast to a particular call.

### A separate linear-limit test

Reading the printed gate as the nonlinear block, the prediction has a linear term plus an average gated nonlinear term. The [source](https://github.com/cran/starvars/blob/6baf13ef5e9388f56a7d28737db0df8713bab90e/R/predict.VLSTAR.R#L147-L166) also includes the linear block inside the bootstrap average. With fixed gate and common draws the difference is the average of B₁ᵀ z_b over resampled regressors. For 1.1.10, seed 261088 and component one that term was 8.831. This differs from switching the transition index. Independent vectorized reconstruction of both calls agreed within 4.55 × 10⁻¹³.

In the [controlled experiment](../study1110/limit.R), a synthetic fitted object has intercept c, zero slopes, zero nonlinear block and zero residuals. The single-linear-term reading gives c at both steps. We observed c then 2c in [all 18 combinations](../study1110/controls.txt) of two revisions, dimensions 3, 4 and 6, and draw counts 2, 31 and 1,000. The Lean results bootstrapDifference and bootstrapLinearLimit check the algebra given the reduction. They do not verify the R interpreter or determine the intended gate convention. The limiting case warrants clarification before interpreting a scientific effect.

## Reproduction and computational cost

From the repository root run `python3 study1110/recheck.py` with network access. The screening and archive scripts print live observations and remote content can change. For the [R experiment](https://github.com/marchonmarchon/LeanCAP/actions/runs/52724667744/job/163178845820), review and run `bash study1110/refit.sh` on a fresh disposable Ubuntu 24.04 host. It installs system packages and executes pinned external R code.

The [paired benchmark](https://github.com/marchonmarchon/LeanCAP/actions/runs/52724565712/job/163178495688) alternated order on 1,000 seeded square-free monic polynomials of degrees 2 through 6. Median partition search fell from 20.324 to 0.607 ms, a ratio of 33.47. All partitions agreed and SymPy confirmed every count. In a separate timing pass the respective medians for LeanCAP, SymPy Sturm and mpmath were 0.819, 0.291 and 2.548 ms. The programs return different evidence. SymPy was fastest for counting. This experiment excludes Lean elaboration and proof replay. Run `python bench1110.py` in the installed environment. The [mathematical guide](../MATH1110.md) describes certificate scope and limits.
