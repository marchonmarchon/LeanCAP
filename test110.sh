#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$(cat .venv/lean-path)"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 test110.py
cli=.venv/bin/leancap
run_count() {
  local m=$1 expected=$2 charts=$3
  "$cli" trace "examples110/$m.json" --charts "$charts" --step 0.02 -o "$d/$m.json"
  "$cli" count-path "$d/$m.json" --model "examples110/$m.json" -o "$d/$m.lean" | tee "$d/$m.log"
  grep -Fx "exact nondegenerate critical point count on chart union $expected" "$d/$m.log"
}
run_count hidden 2 1
cmp "$d/hidden.lean" examples110/Count.lean
run_count none 0 1
run_count one 1 1
run_count three 3 1
run_count linear 0 1
run_count harvest 1 3
"$cli" check-path examples110/hidden.path.json --model examples110/hidden.json | tee "$d/old"
grep -F 'No folds certified. Absence has not been proved.' "$d/old"
"$cli" count-path examples110/hidden.path.json --model examples110/hidden.json | tee "$d/count-old"
grep -Fx "exact nondegenerate critical point count on chart union 2" "$d/count-old"
"$cli" verify examples110/nilpotent.fold.json --model examples110/nilpotent.json
if "$cli" count-path examples11/coupled.path.json --model examples10/coupled.json >"$d/unsupported" 2>&1; then exit 1; fi
grep -F 'count unresolved' "$d/unsupported"
sed 's/S.card = 2/S.card = 1/' examples110/Count.lean > "$d/WrongCount.lean"
if lean -j1 -s 65536 "$d/WrongCount.lean" > "$d/wrong.log" 2>&1; then exit 1; fi
grep -F '⊢ False' "$d/wrong.log"
echo 'PASS Lean rejected the changed cardinality'
