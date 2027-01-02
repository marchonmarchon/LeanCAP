"""Native packaging and Studio smoke check, no access outside localhost."""
import hashlib, json, platform, sys, threading, urllib.request
from pathlib import Path
import leandog, launch3

def check():
    print(platform.platform(),platform.machine(),sys.version,leandog.__version__,flush=True)
    assert leandog.__version__=='3.0.0rc1'
    root=Path(__file__).resolve().parent
    for entry in (root/'SHA256SUMS').read_text().splitlines():
        sha,name=entry.split('  ',1)
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==sha,name
    with launch3.server() as server:
        threading.Thread(target=server.serve_forever,daemon=True).start()
        try:
            with urllib.request.urlopen('http://'+server.address,timeout=10) as response:
                assert response.status==200 and b'RC1' in response.read()
        finally:server.shutdown()
    print('RC1 source hashes and Studio HTTP startup passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check()
