#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 generate_full.py 16 "$work/full.json"
cmp "$work/full.json" full16.json
python3 import_full.py full16.json > "$work/w.lean"
cmp "$work/w.lean" LeanCAP/Witness.lean
lean --run Tables.lean | python3 cache_table.py > "$work/t.lean"
cmp "$work/t.lean" LeanCAP/Table.lean
lean -s 65536 Reject.lean
echo "PASS regenerated witness, interval table, negative tests and direct evaluation"
