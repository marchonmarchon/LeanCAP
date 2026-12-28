#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 discover.py circle.json > "$tmp/witness.json"
cmp circle-witness.json "$tmp/witness.json"
python3 discover.py circle.json --lean Discovered > "$tmp/Discovered.lean"
cmp LeanCAP/Discovered.lean "$tmp/Discovered.lean"
python3 discover.py discovery3.json --bits 9 --lean Found3 > "$tmp/Found3.lean"
cmp LeanCAP/Found3.lean "$tmp/Found3.lean"
echo 'PASS: automatic discovery regenerated both Lean proofs and circle witness.'
python3 - "$tmp" <<'PY'
import json,sys
from pathlib import Path
from discover import discover
from sparse import generate
for system in ([[[1,[2]],[1,[0]]]], [[[0,[1]]]]):
    try: discover({"system":system})
    except ValueError as e:
        if 'search exhausted' not in str(e): raise
    else: raise RuntimeError('invalid witness')
print('PASS: no certificate returned for x²+1 or an identically singular Jacobian.')
d=json.load(open("circle-witness.json"))
d["limits"][1]="1/4"
(Path(sys.argv[1])/"Broken.lean").write_text(generate(d,"Broken"))
PY
if lean "$tmp/Broken.lean" > "$tmp/log" 2>&1; then exit 1; fi
grep -q 'error: unsolved goals' "$tmp/log"
grep -q '⊢ False' "$tmp/log"
echo 'PASS: Lean rejected a tampered discovered Lipschitz bound.'
