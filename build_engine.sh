#!/usr/bin/env bash
# Lightweight build from a source checkout with the pinned dependencies in LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for f in Interval Fold Tube Crossing Banach Jet Fixed Sparse CheckSystem Box Dot Inverse Fredholm Augmented Pack Regular System CertFold Auto Engine Section Uniform Stitch Cached Atlas GraphCount Classification Elimination Spectral Chemotaxis Enclose NormalForms Robust Dynamics; do
  lean -j1 -s 65536 -o "LeanCAP/$f.olean" "LeanCAP/$f.lean"
  echo "PASS clean build $f"
done
python3 -S leancap verify examples10/coupled.fold.json --model examples10/coupled.json
