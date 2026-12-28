#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 certificate.py search quintic.json > "$tmp/cert.json"
cmp "$tmp/cert.json" witness.json
python3 certificate.py import witness.json > "$tmp/Generated.lean"
cmp "$tmp/Generated.lean" LeanCAP/Generated.lean
echo 'PASS: regenerated exact witness and Lean source.'
python3 - "$tmp" <<'PY'
import json,sys,pathlib
d=json.load(open("witness.json"))
d["charts"][0]["q"]="1/8"
d["charts"][1]["halves"]=1
(pathlib.Path(sys.argv[1])/"bad.json").write_text(json.dumps(d))
PY
python3 certificate.py import "$tmp/bad.json" > "$tmp/Bad.lean"
if lean "$tmp/Bad.lean" > "$tmp/log" 2>&1; then
  echo 'ERROR: invalid certificate accepted'
  exit 1
fi
grep -q 'Bad.lean:5:.*error: unsolved goals' "$tmp/log"
grep -q 'Bad.lean:11:.*error: unsolved goals' "$tmp/log"
grep -q "^case hi" "$tmp/log"
grep -q "^case sl" "$tmp/log"
echo 'PASS: Lean rejected underestimated contraction and oversized step.'
