#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -S test10.py
python3 -S examples10/crosscheck.py
for model in coupled sanity; do
  python3 leancap discover "examples10/$model.json" -o "$tmp/$model.json"
  if [ "$model" = coupled ]; then
    cmp examples10/coupled.fold.json "$tmp/$model.json"
    python3 -S leancap export "$tmp/$model.json" -o "$tmp/Coupled.lean"
    cmp examples10/Coupled.lean "$tmp/Coupled.lean"
    echo 'PASS byte-identical coupled witness and Lean export'
  fi
  python3 -S leancap verify "$tmp/$model.json" --model "examples10/$model.json"
done
if python3 -S leancap verify "$tmp/coupled.json" --model examples10/sanity.json >"$tmp/error" 2>&1; then exit 1; fi
grep -q 'different input model' "$tmp/error"
python3 - "$tmp" <<'PY'
from cap10 import load,render,Path,sys
root=Path(sys.argv[1])
c=load(root/'sanity.json')
c['inverse'][0]=[0]*3
(root/'Bad.lean').write_text(render(c).split('theorem fold :')[0])
PY
if lean -j1 -s 65536 "$tmp/Bad.lean" >"$tmp/bad" 2>&1; then exit 1; fi
grep -Ei "evaluated to .?false|reduced to .?false|is false|decide.*failed|kernel.*mismatch" "$tmp/bad" || { cat "$tmp/bad"; exit 1; }
echo 'PASS Lean rejected corrupted inverse without Python validation'
