#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp continue_pal.py full_bratu.py full16.json emit_pal.py "$work/"
(
  cd "$work"
  python3 continue_pal.py
  python3 emit_pal.py cubic > CPath.lean
  python3 emit_pal.py bratu > BPath.lean
)
for f in cubic08.json bratu08.json; do cmp "$work/$f" "$f"; done
for f in CPath.lean BPath.lean; do cmp "$work/$f" "LeanCAP/$f"; done
python3 audit_pal.py
lean -s 65536 Negative.lean
echo "PASS exact regeneration, independent rational validation, negative tests"
