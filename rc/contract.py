"""LeanDog 1.0 contract tests. Run under Python 3.12 from any directory."""
import hashlib,json,subprocess,sys,tomllib
from pathlib import Path
from fractions import Fraction
p=Path(__file__).resolve().parent
root=p.parent
cfg=json.loads((p/'contract.json').read_text())
def cli(*args):
    return subprocess.check_output([sys.executable,'-S',str(root/'leancap'),*args],text=True)
assert cli('--version').strip()=='LeanDog '+cfg['version']
for cmd in cfg['commands']:
    helptext=cli(cmd,'--help')
    assert 'input' in helptext and cmd in helptext
lake=tomllib.loads((root/'lakefile.toml').read_text())
assert lake['version']==cfg['version']
packages=json.loads((root/'lake-manifest.json').read_text())['packages']
assert len(packages)==9 and all(len(x['rev'])==40 for x in packages)
assert packages[-1]['rev']==lake['require'][0]['rev']
assert [l.strip() for l in (p/'Public.lean').read_text().splitlines() if l.startswith('#check')]==['#check '+x for x in cfg['public']]
assert [l.strip() for l in (p/'Public.lean').read_text().splitlines() if l.startswith('import')]==['import '+x for x in cfg['imports']]
def read(s):
    d=json.loads((p/s).read_text())
    assert set(d)==set(cfg['schemas'][d['schema']])
    return d
for ex in (root/"examplesBeta").glob("*.json"): read(ex)
for ex in (root/"examples203").glob("*.json"): read(ex)
for ex in (root/"examples202").glob("*.json"): read(ex)
for ex in (root/"examples130").glob("*.json"): read(ex)
for ex in (root/"examples140").glob("*.json"):
    d=json.loads(ex.read_text())
    keys=set(cfg["schemas"][d["schema"]])
    assert keys<=set(d)<=keys.union(cfg["optional_fields"][d["schema"]])
m=read('rational.json')
assert m['equations']==[["+", "x","y"],["+",["+",["*","x","x"],["*","y",["+","x","y"]]],["+","p","-2/3"]]]
assert m['states']==['x','y'] and m['parameter']=='p'
# Substitution y=-x gives p=2/3-x^2. Both normalizations describe the same fold.
a=read('rational.path.json')
assert len(a['charts'])==3 and len(a['seams'])==2 and len(a['folds'])==1 and a['stop'] is None
for c in [read('rational.fold.json'),a['folds'][0]['certificate']]:
    assert c['model']==m==a['model']
    assert c['sha256']==a['sha256']==hashlib.sha256(json.dumps(m,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    k=c['pivot']
    assert k in (0,1)
    exact=[0,0,1-2*k,2*k-1,Fraction(2,3)]
    den=2**cfg['scale_bits']
    assert c['radius']==2**176
    for v,x in zip(c['center'],exact,strict=True):
        assert abs(v-den*x)<c['radius']
print('PASS CLI commands, legacy fixtures, nine pinned dependencies, both exact rational enclosures')
