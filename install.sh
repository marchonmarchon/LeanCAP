#!/usr/bin/env bash
# Project-local installation, with an optional already populated dependency cache.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != --cached) ]]; then echo 'usage: bash install.sh [--cached]' >&2; exit 1; fi
unset PYTHONPATH PYTHONHOME
python3 -c "import sys; assert sys.version_info[:2]==(3,12), 'Use Python 3.12'"
lean --version | grep -F 'version 4.28.0,'
python3 -m venv .venv
.venv/bin/python -m pip install --disable-pip-version --only-binary=:all: --require-hashes -r requirements.lock
.venv/bin/python -m pip check
if [[ ${1:-} != --cached ]]; then
  unset LEAN_PATH
  lake exe cache get
  paths=$(lake env printenv LEAN_PATH)
  LEAN_PATH=$(python3 -c 'import os,sys; print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$paths")
  export LEAN_PATH
else
  : "${LEAN_PATH:?Set LEAN_PATH to the prebuilt Mathlib and dependency directories}"
fi
mkdir -p .venv/bin
printf '%s\n' "$LEAN_PATH" >.venv/lean-path
cp rc/launcher .venv/bin/leancap
chmod +x .venv/bin/leancap
bash build_engine.sh
.venv/bin/leancap --version
