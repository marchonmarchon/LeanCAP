#!/usr/bin/env bash
# Run after verify.sh, with Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
dest=$(mktemp -d)
export CAP_LOG="$dest/measurements.jsonl"
echo "Saving benchmark observations under $dest"
python3 profile09.py | tee "$dest/search.txt"
python3 bench09.py RowProfile lean -j1 -s 65536 --run RowProfile.lean | tee "$dest/evaluation.txt"
if [ "${1:-}" = "--proofs" ]; then
  mkdir -p "$dest/LeanCAP"
  cp LeanCAP/*.olean "$dest/LeanCAP/"
  export LEAN_PATH="$dest:$LEAN_PATH"
  for m in Bench Columns Located Reaction RDData RDTable RDCells RDRows RDFold B32Data B32Table B32Cells B32Rows B32Fold; do
    python3 bench09.py "$m" lean -j1 -s 65536 -o "$dest/LeanCAP/$m.olean" "LeanCAP/$m.lean"
  done
  for b in Cells Reaction Large; do
    python3 bench09.py "Replay$b" lean -j1 -s 65536 --run "Replay$b.lean"
  done
fi
python3 summarize09.py "$dest"
