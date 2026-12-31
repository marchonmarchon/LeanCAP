"""Check a release candidate archive independently against the committed tree."""
import hashlib
from pathlib import Path
import subprocess
import sys
import zipfile

root=Path(__file__).resolve().parents[1]
def git(*args):
    return subprocess.check_output(["git",*args],cwd=root)

items={}
for record in git("ls-tree","-rz","HEAD").split(b"\0"):
    if record:
        metadata,path=record.split(b"\t",1)
        mode,kind,oid=metadata.split()
        assert mode in (b"100755",b"100644") and kind==b"blob"
        items["LeanCAP/"+path.decode()]=(int(mode,8),oid)
with zipfile.ZipFile(sys.argv[1]) as archive:
    assert len(archive.namelist())==len(items) and set(archive.namelist())==items.keys()
    for entry in archive.infolist():
        mode,oid=items[entry.filename]
        data=archive.read(entry)
        assert entry.external_attr >> 16 == mode,entry.filename
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest().encode()==oid,entry.filename
print("PASS archive matches every committed path, file and mode",len(items))
