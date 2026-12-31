"""Release invariants, cross-version evidence replay and negative controls."""
import io
import json
import shutil
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path
from studio.research import ROOT, encode, load_example, package, review
from test200 import forge

version = "2.0.0-rc.1"
for path in ("README.md", "CITATION.cff", "lakefile.toml", "rc/contract.json"):
    assert version in (ROOT/path).read_text(), path
for alias in ("leandog", "leancap"):
    assert subprocess.check_output([sys.executable, str(ROOT/alias), "--version"],
                                   text=True).strip() == "LeanDog " + version

def reject(data):
    try:
        review(data)
    except ValueError:
        return
    raise AssertionError("invalid evidence accepted")

with tempfile.TemporaryDirectory() as folder:
    base = Path(folder)
    shutil.copyfile(ROOT/"install.sh", base/"install.sh")
    stale = base/".venv"
    stale.mkdir()
    sentinel = stale/"preserve"
    sentinel.write_text("keep")
    bad = subprocess.run(["bash", "install.sh"], cwd=base, capture_output=True, text=True)
    assert bad.returncode and "Existing .venv" in bad.stderr and sentinel.read_text()=="keep"
    (stale/"bin").mkdir()
    (stale/"pyvenv.cfg").write_text("version = 3.11")
    (stale/"bin/python").symlink_to("/bin/false")
    bad = subprocess.run(["bash", "install.sh"], cwd=base, capture_output=True, text=True)
    assert bad.returncode and "Existing .venv" in bad.stderr and sentinel.read_text()=="keep"

blob,r = package(load_example("source"),False)
assert review(blob)["submittedVersion"]==version
with zipfile.ZipFile(io.BytesIO(blob)) as z:
    env=json.loads(z.read("environment.json"))
for change in (dict(version="2.0.0-beta.1"),dict(source_manifest="0"*64),
               dict(toolchain="other"),dict(dependencies="0"*64)):
    reject(forge(blob,"environment.json",encode(dict(env,**change))))
reject(forge(blob,"CITATION.cff",b"changed"))
reject(b"not a zip")
reject(blob+b" "*4_000_001)
for total,size in [(25,1),(1,12_000_001)]:
    out=io.BytesIO()
    with zipfile.ZipFile(out,"w",zipfile.ZIP_DEFLATED) as z:
        for i in range(total):z.writestr(str(i),b"x"*size)
    reject(out.getvalue())
print("PASS RC1 metadata, installer refusal without overwrite and evidence controls")

if len(sys.argv)==2:
    for key in ("source","brusselator","adaptive","automatic","diffusion"):
        old=(Path(sys.argv[1])/(key+".zip")).read_bytes()
        result=review(old)
        assert result["submittedVersion"]=="2.0.0-beta.1"
        assert result["input"]==load_example(key)
        if key in ("automatic","diffusion"):
            assert result["report"]["status"]=="Lean replay" and result["checks"]
        reject(forge(old,"CITATION.cff",b"wrong reference"))
        print("PASS Beta 1 regeneration",key,result["report"]["status"])
