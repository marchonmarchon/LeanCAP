#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cli="${LEANCAP:-$PWD/../.venv/bin/leancap}"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for f in fit0 lake0; do
  "$cli" discover "$f.json" -o "$d/$f.cert"
  cmp "$d/$f.cert" "$f.json.cert"
  "$cli" export "$d/$f.cert" --model "$f.json" -o "$d/$f.lean"
  cmp "$d/$f.lean" "$f.lean"
  "$cli" verify "$d/$f.cert" --model "$f.json"
done
python3 -I -S exact.py
