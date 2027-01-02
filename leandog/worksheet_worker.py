"""Private untrusted worker. No verifier imports."""
from pathlib import Path
import sys,json
p=Path(__file__).resolve().parent
sys.path.insert(0,str((p if (p/'Translator').is_dir() else p.parent)/'Translator'))
from translate import propose
try:
    _,lang,path,*names=sys.argv
    print(json.dumps(propose(Path(path).read_bytes(),lang,names)))
except Exception as e:
    print(str(e),file=sys.stderr)
    sys.exit(2)
