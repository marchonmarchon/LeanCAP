"""Reconstruct the release source ZIP from a verified release tree. No Git required."""
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile, ZipInfo

root = Path(__file__).resolve().parents[1]
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 rc/package.py NEW.zip")
manifest = (root / "SHA256SUMS").read_bytes()
files = {"SHA256SUMS": manifest}
for row in manifest.decode("utf-8").splitlines():
    digest, name = row.split("  ", 1)
    path = (root / name).resolve()
    if not path.is_relative_to(root) or path.relative_to(root).as_posix() != name or name in files:
        raise SystemExit(f"invalid path {name!r}")
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise SystemExit(f"checksum mismatch for {name}")
    files[name] = data
# Store without compression to avoid differences between zlib versions.
with ZipFile(sys.argv[1], "x") as archive:
    for name, data in sorted(files.items()):
        entry = ZipInfo("LeanCAP/" + name, (1980, 1, 1, 0, 0, 0))
        entry.create_system = 3
        exe = name.endswith(".sh") or name in ("leancap", "leandog", "rc/launcher")
        entry.external_attr = (0o100755 if exe else 0o100644) << 16
        archive.writestr(entry, data)
print(sha256(Path(sys.argv[1]).read_bytes()).hexdigest(), sys.argv[1])
