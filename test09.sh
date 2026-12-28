#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 generate_full.py 32 "$tmp/B32.json"
python3 reaction.py "$tmp/RD.json"
for model in B32 RD; do
  cmp "$tmp/$model.json" "$model.json"
  printer=Print32.lean
  if [ "$model" = RD ]; then printer=PrintRD.lean; fi
  python3 gen_data.py "$model" >"$tmp/Data.lean"
  lean -s 65536 --run "$printer" | python3 gen_table.py "$model" >"$tmp/Table.lean"
  python3 gen_cells.py "$model" >"$tmp/Cells.lean"
  python3 gen_rows.py "$model" >"$tmp/Rows.lean"
  for part in Data Table Cells Rows; do
    cmp "$tmp/$part.lean" "LeanCAP/$model$part.lean"
  done
  echo "PASS $model regenerated witness and four Lean modules"
done
python3 audit09.py
lean -s 65536 Reject09.lean
echo "PASS sparse corruption tests"
