"""Assemble the private wheel without copying generated proofs or old engines."""
from pathlib import Path
import tempfile,shutil,subprocess,sys
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
with tempfile.TemporaryDirectory() as d:
    t=Path(d);pkg=t/'leandog'
    shutil.copytree(root/'leandog',pkg,ignore=shutil.ignore_patterns('__pycache__'))
    for part in ('Core','Translator'):
        shutil.copytree(root/part,pkg/part,ignore=shutil.ignore_patterns('__pycache__','*.olean','.lake','lake-manifest.json'))
    shutil.copy(root/'LICENSE',t)
    shutil.copy(root/'NOTICE.txt',t)
    shutil.copy(root/'admission.json',pkg)
    (t/'pyproject.toml').write_text("""[build-system]
requires=["setuptools>=68","wheel"]
build-backend="setuptools.build_meta"
[project]
name="leandog"
version="3.0.0rc1"
requires-python=">=3.12"
dependencies=["sympy==1.14.0","mpmath==1.3.0"]
[project.optional-dependencies]
notebook=["ipykernel","nbclient","nbformat"]
[tool.setuptools]
packages=["leandog"]
[tool.setuptools.package-data]
leandog=["admission.json","Core/*","Core/examples/*","Translator/*"]
""")
    subprocess.run([sys.executable,'-m','pip','wheel','--no-deps','--no-build-isolation','--no-index','-w',str(out),'.'],cwd=t,check=True)
