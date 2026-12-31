#!/usr/bin/env bash
# Project-local installation, with an optional already populated dependency cache.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != --cached) ]]; then echo 'usage: bash install.sh [--cached]' >&2; exit 1; fi
unset PYTHONPATH PYTHONHOME
if [[ -e .venv || -L .venv ]]; then
  if [[ -L .venv || ! -f .venv/pyvenv.cfg || ! -x .venv/bin/python ]] ||
     ! .venv/bin/python -I -c 'import sys; sys.exit(sys.version_info[:2] != (3,12) or sys.prefix == sys.base_prefix)'; then
    echo "Existing .venv is not a compatible local Python 3.12 environment. Preserve it and install into a fresh checkout." >&2
    exit 1
  fi
fi
export PATH="$PATH:$HOME/.elan/bin:$HOME/.local/bin"
if ! command -v lean >/dev/null || ! command -v lake >/dev/null; then
  echo 'Lean and Lake are required. Install elan as described in README.md, then rerun bash install.sh.' >&2
  exit 1
fi
if ! lean --version | grep -F 'version 4.28.0,'; then
  echo 'Check the Lean toolchain with elan toolchain install leanprover/lean4:v4.28.0' >&2
  exit 1
fi
py=''
for candidate in python3 python3.12; do
  if "$candidate" -c 'import sys, venv; sys.exit(sys.version_info[:2] != (3,12))' 2>/dev/null; then
    py=$candidate
    break
  fi
done
if [[ -z "$py" ]] && command -v uv >/dev/null; then
  py=$(uv python find --no-project 3.12 2>/dev/null || true)
fi
if [[ -z "$py" || ! -x "$(command -v "$py")" ]]; then
  echo 'Python 3.12 with venv is required. With uv installed, run uv python install 3.12 and retry.' >&2
  exit 1
fi
if [[ ! -d .venv ]]; then
  "$py" -m venv .venv
fi
export PATH="$PWD/.venv/bin:$PATH"
.venv/bin/python -m pip install --disable-pip-version --only-binary=:all: --require-hashes -r requirements.lock
.venv/bin/python -m pip check
if [[ ${1:-} != --cached ]]; then
  unset LEAN_PATH
  lake exe cache get || { sleep 8; lake exe cache get; }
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
cp .venv/bin/leancap .venv/bin/leandog
bash build_engine.sh
test "$(.venv/bin/leandog --version)" = "$(.venv/bin/leancap --version)"
.venv/bin/leandog --version
