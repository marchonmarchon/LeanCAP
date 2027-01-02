"""Internal compiler worker. Public clients also validate and replay in the parent."""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str((here if (here/'Core').is_dir() else here.parent)/'Core'))
from verify import verify
try:
    _,file,label,folder=sys.argv
    verify(Path(file).read_bytes(),label,Path(folder))
except Exception as exc:
    print('Unverified:',exc,file=sys.stderr)
    sys.exit(1)
