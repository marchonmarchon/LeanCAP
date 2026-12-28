#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
partial(){
  local status=0
  "$@" || status=$?
  test "$status" = 2
}
partial python3 leancap trace examples11/boundary.json --charts 5 --step 0.00325 --retries 0 -o "$d/prefix.json"
partial python3 -S leancap check-path "$d/prefix.json" --model examples11/boundary.json >"$d/log" 2>&1 || { cat "$d/log"; exit 1; }
cat "$d/log"
grep -q 'PASS connected branch, 0 fold proofs' "$d/log"
echo 'PASS kernel-verified partial result and explicit non-completion status'
