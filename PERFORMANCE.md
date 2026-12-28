# LeanCAP 0.9 performance

Linux x86-64, Xeon Platinum 8573C, shared host, Python 3.12.16 and Lean 4.28.0. The observations are specific to this run. Use python3 summarize09.py to recompute the medians and stage sums from performance/. The benchmark script records new observations separately.

## Matched evaluator comparisons

Each trial checks all contraction rows for one cached interval table. RowProfile.lean verifies the support before timing, then evaluates dense, compressed, compressed and dense in that order twice under lean --run. All results must be true. Speedup is the ratio of the two medians, with four samples per method.

| System | Augmented dimension | Stored cells / dense | Dense ms | Compressed ms | Speedup |
|---|---:|---:|---:|---:|---:|
| Reaction-diffusion | 21 | 119 / 441 | 27.943 | 13.309 | 2.10× |
| Bratu 16 | 33 | 141 / 1,089 | 103.939 | 26.737 | 3.89× |
| Bratu 32 | 65 | 347 / 4,225 | 646.258 | 135.366 | 4.77× |

This measures the change of row algorithm within one version. It excludes search, table generation, verification of sparsity, kernel checking and replay. The independent Bratu 32 stencil checker uses 285 structural entries. The automatically differentiated interval table retains 347 cells because some exact cancellations are lost in interval evaluation. The matrix used as approximate inverse remains dense.

## Bratu numerical scaling

| Nodes | Variables | Search s | Integer check ms | Compact JSON bytes |
|---|---:|---:|---:|---:|
| 8 | 17 | 0.0806 | 2.489 | 15,852 |
| 16 | 33 | 0.4119 | 6.618 | 60,538 |
| 32 | 65 | 9.3246 | 64.193 | 236,123 |

profile09.py times one 75-decimal-digit Newton search and the median of five separate integer checks at each size. These are Python measurements. The eight-node case is a scaling sample only. The 16- and 32-node outputs must equal their distributed witnesses.

## Lean checking cost

Each proof stage was timed once successfully with cached dependencies and one Lean worker. The logs give the last successful measurement per stage, excluding failed development attempts. Some processes overlapped, with memory contention. Wall sums add individual durations and do not measure elapsed time for a clean installation. RSS is the largest individual child process in each group.

The reaction group includes Reaction and the five RD modules. The Bratu group includes the five B32 modules. Neither includes the shared framework, witness discovery or table printers. The first replay group combines Bench, Columns and Located with B32Data, B32Table and B32Cells. The other two groups cover the six reaction modules and the last two B32 modules respectively.

The most expensive new compilation was B32Rows at 464.805 seconds, about 70% of the Bratu-specific build. B32Cells took 126.880 seconds and had the highest measured memory use. Improving proof reduction for the row bounds is the clearest next optimization. There is no measured end-to-end speedup against a fully dense 32-node kernel proof.

### Recorded observations

    RD: stage sum 79.79 s wall, 79.71 s CPU, peak single-process RSS 3.35 GiB
    B32: stage sum 664.32 s wall, 649.23 s CPU, peak single-process RSS 5.44 GiB
    shared + Bratu cells replay: stage sum 66.86 s wall, 66.71 s CPU, peak single-process RSS 2.93 GiB
    reaction replay: stage sum 41.23 s wall, 40.35 s CPU, peak single-process RSS 2.86 GiB
    Bratu rows and fold replay: stage sum 359.87 s wall, 354.37 s CPU, peak single-process RSS 2.60 GiB
