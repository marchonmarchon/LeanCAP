#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
cd "$root"
cli="$root/.venv/bin/leancap"
"$root/.venv/bin/python" -I -S examples120/independent.py
"$root/.venv/bin/python" test120.py
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cd "$d"
for spec in 'examples11/cubic Cubic 2' 'examples120/mixed Mixed 2' 'examples120/lift Lift 2' 'examples120/quartic Quartic 3' 'rc/rational Rational 1'; do
  read -r f name k <<< "$spec"
  "$cli" count-path "$root/$f.path.json" --model "$root/$f.json" -o "$name.lean" | tee "$name.log"
  grep -Fx "exact nondegenerate critical point count on chart union $k" "$name.log"
  cmp "$name.lean" "$root/examples120/$name.lean"
done
