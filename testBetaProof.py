from studio.research import load_example
from reconcile180 import certificate,replay
src,r=certificate(load_example('diffusion'))
print(r,flush=True)
print(replay(src)[-350:],flush=True)
true='theorem sample2 : Growing'
assert true in src
try: replay(src.replace(true,'theorem sample2 : Quiet'))
except ValueError as exc: assert 'error' in str(exc)
else: raise AssertionError('accepted a reversed growth claim')
print('PASS diffusion proof and rejected false quiet mode')
