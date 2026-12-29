#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
if [[ -f LeanCAP/rc/contract.json ]];then root=$PWD/LeanCAP;fi
export LEAN_PATH="$root:$(cat "$root/.venv/lean-path")"
export ELAN_TOOLCHAIN="$(cat "$root/lean-toolchain")"
export PYTHONPATH="$root"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
"$root/.venv/bin/python" - "$d" <<'PY'
import json,sys,cap10,hashlib
from pathlib import Path
target=Path(sys.argv[1])
files=sorted(Path('pilots').glob('*.fold.json'))
assert len(files)==18
names=set()
with (target/'Generated.lean').open('w') as out:
 print('import LeanCAP.Engine',file=out)
 for f in files:
  m=cap10.load(f.with_name(f.name.replace('.fold','')))
  c=cap10.load(f)
  assert c['model']==m and c['sha256']==cap10.digest(m)
  cap10.validate(c)
  assert c['sha256'] not in names
  names.add(c['sha256'])
  code=cap10.render(c)
  assert code==f.with_name(f.name.replace('.fold.json','.lean')).read_text()
  assert code.startswith('import LeanCAP.Engine\n')
  print(f.name,c['sha256'],hashlib.sha256(code.encode()).hexdigest())
  print(code.split('\n',1)[1],file=out)
 for name in sorted(names):
  print('#check LeanCAP.Input.M'+name+'.fold',file=out)
PY
cd "$d"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -s 65536 -o Generated.olean Generated.lean
lean -j1 -s 65536 --run "$root/ReplayGenerated.lean"
lean -j1 -s 65536 "$root/AuditGenerated.lean"
echo 'PASS 18 pilot exports and kernel replay'
