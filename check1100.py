"""Check batch outputs against independent expectations and malformed source controls."""
from pathlib import Path
import json,sys,tempfile
from fractions import Fraction as F
from investigate1100 import extract

root=Path(sys.argv[1])
rows=json.loads((root/'report.json').read_text())
assert rows['status'].startswith('Lean replay')
a,b=rows['cases']
assert a['id']=='chemotaxis' and a['repair']=='impossible'
assert a['materiality']=='classification change'
assert b['id']=='gray-scott' and b['repair']=='feasible'
assert b['materiality']=='field changed with same local classification'
assert F(b['nearest'][0])==F('0.06268')
for r in (a,b):
    k=r['id']
    actual=json.loads((root/k/'audit.json').read_text())
    expected=json.loads(Path('examples170',k+'.json').read_text())
    for side in ('left','right'):
        for field in ('rhs','parameters','language'):
            assert actual[side][field]==expected[side][field]
with tempfile.TemporaryDirectory() as td:
    p=Path(td)/'file'
    for text in ('a=1\na=2\ndx=x\ndy=y','a=1\ndy=y','a=1/0\ndx=x\ndy=y'):
        p.write_text(text)
        try:extract(p.parent,dict(file='file',language='python',parameters=['a'],locator='test'),['x','y'])
        except ValueError: pass
        else:raise AssertionError(text)
print('PASS batch extraction, materiality, repair, exclusion and malformed inputs')
