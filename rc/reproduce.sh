#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
unset PYTHONPATH PYTHONHOME
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cli="$root/.venv/bin/leancap"
export LEAN_PATH="$root:$(cat "$root/.venv/lean-path")"
export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
"$root/.venv/bin/python" -S "$root/rc/contract.py"
lean -j1 "$root/rc/Public.lean" | tee public.out
cmp public.out "$root/rc/public.expected"
cp "$root/rc/rational.json" model.json
"$cli" discover model.json -o fold.json
"$cli" trace model.json --charts 3 --step 0.03 -o path.json
"$cli" inspect fold.json --model model.json
"$cli" inspect-path path.json --model model.json
"$cli" export fold.json --model model.json -o RationalFold.lean
"$cli" export-path path.json --model model.json -o RationalPath.lean
for f in fold path; do cmp "$f.json" "$root/rc/rational.$f.json"; done
for f in RationalFold RationalPath; do cmp "$f.lean" "$root/rc/$f.lean"; done
echo 'PASS identical certificates and Lean sources from an unrelated working directory'
if "$cli" verify fold.json --model "$root/examples10/sanity.json" >mismatch.log 2>&1; then exit 1; fi
grep -q 'different input model' mismatch.log
if "$cli" export fold.json -o RationalFold.lean >overwrite.log 2>&1; then exit 1; fi
grep -q 'File exists' overwrite.log
echo 'PASS mismatched model and overwrite rejected'
"$cli" verify fold.json --model model.json
"$cli" check-path path.json --model model.json
echo 'PASS fresh model discovery, trace, export, replay, dependencies and axiom checks'
