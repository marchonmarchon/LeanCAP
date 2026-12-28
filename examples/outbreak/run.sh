#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case ${1:-verify} in preview|verify) ;; *) echo 'Use bash run.sh [preview|verify]'; exit 2;; esac
leancap --version
out=$(mktemp -d ./results.XXXXXX)
echo "Output in $out"
for n in up down; do
  cert="$out/$n.fold.json"
  leancap discover "$n.json" -o "$cert"
  python3 - "$cert" <<'PY'
import json,sys
c=json.load(open(sys.argv[1]))['center']
print('Candidate x = %.12f, r = %.12f' % (c[0]/2**256,c[-1]/2**256))
PY
  if [[ ${1:-verify} == verify ]]; then
    leancap export "$cert" --model "$n.json" -o "$out/$n.lean"
    leancap verify "$cert" --model "$n.json" 2>&1 | tee "$out/$n.log"
    echo "$n verified"
  fi
done
