#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -s 65536 --version
python3 coverage.py
for m in Fold Tube Crossing Example Chain Banach Cubic Inverse Fredholm Adaptive Implicit Polynomial Backtrack Generated Box FoldData Mixed Rectangular Geometry Enclosure Track Benchmark Interval Jet Bratu JetTests Run Discovered Found3 BratuRun BratuBounds GlobalBratu Fixed Stencil Checks Shoot Transport Concave Peak Bratu16 Sparse SparseTest Regular CheckSystem Dot System Augmented Consequences Pack CertFold Auto Engine SmallFold Grid BratuModel Witness Location Cached Table Cells Rows GridCheck FullFold Section Uniform Stitch Atlas Models CPath CPass Both BPath BPass Through Maximum Strict Bench Columns Located B32Data B32Table B32Cells B32Rows B32Fold Reaction RDData RDTable RDCells RDRows RDFold GridMaximum GraphCount Classification Elimination Spectral Chemotaxis Enclose NormalForms Robust Dynamics; do
  lean -j1 -s 65536 -o LeanCAP/$m.olean LeanCAP/$m.lean
done
lean -s 65536 LeanCAP.lean
lean -s 65536 Audit.lean
lean -j1 -s 65536 AuditAll.lean
lean -s 65536 Counts.lean
lean -s 65536 --run Replay.lean
lean -j1 -s 65536 --run ReplayPAL.lean
lean -j1 -s 65536 --run ReplayCubic.lean
lean -j1 -s 65536 --run ReplayMaximum.lean
lean -j1 -s 65536 --run ReplayCells.lean
lean -j1 -s 65536 --run ReplayReaction.lean
lean -j1 -s 65536 --run ReplayLarge.lean
lean -j1 -s 65536 --run ReplayGrid.lean
lean -j1 -s 65536 --run ReplayGraph.lean
lean -j1 -s 65536 --run ReplayClassification.lean
lean -j1 -s 65536 --run ReplayElimination.lean
lean -j1 -s 65536 --run ReplaySpectral.lean
lean -j1 AuditSpectral.lean
lean -j1 --run Replay160.lean
lean -j1 AuditEngine160.lean
lean -j1 -s 65536 --run ReplayEngine.lean
lean -j1 -s 65536 --run ReplayAtlas.lean
bash test_import.sh
python3 crosscheck.py
bash test_sparse.sh
python3 independent.py
bash test_discovery.sh
python3 bratu_check.py

lean -s 65536 SparseSmoke.lean
python3 full_bratu.py
bash test_full.sh
bash test_pal.sh
bash test09.sh
python3 search10.py
bash test10.sh
python3 adaptive11.py
bash test11.sh
bash test_prefix11.sh
bash test110.sh
bash test120.sh
python3 test130.py --lean
python3 test130_random.py
python3 test140.py --lean
python3 test150.py --lean
python3 test160.py --lean
