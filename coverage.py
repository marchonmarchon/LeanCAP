"""Require a one-to-one match of source modules, build loop and replay batches."""
import re
from pathlib import Path
from collections import Counter
src={f.stem for f in Path('LeanCAP').glob('*.lean')}
script=Path('verify.sh').read_text()
build=re.search(r'for m in (.*?); do',script)[1].split()
batches=re.findall(r'--run (Replay\w*\.lean)',script)
seen=[]
for file in batches:
    text=Path(file).read_text().split('let names :=')[1].split('let mut deps')[0]
    names=re.findall(r'`LeanCAP\.(\w+)',text)
    print(file,len(names),'modules')
    seen.extend(names)
if Counter(build)!=Counter(seen) or Counter(seen)!=Counter(list(src)):
    raise ValueError('coverage mismatch')
for m in src:
    text=Path('LeanCAP',m+'.lean').read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b',text):
        raise ValueError('review forbidden declaration or proof shortcut in '+m)
print('PASS all',len(src),'library modules built and replay-listed exactly once')
for root in ('Audit.lean','Counts.lean','LeanCAP.lean'):
    reached=set()
    def walk(path):
        for name in re.findall(r'^import LeanCAP\.(\w+)',Path(path).read_text(),re.M):
            if name not in reached:
                reached.add(name)
                walk(Path('LeanCAP',name+'.lean'))
    walk(root)
    if reached!=src:
        raise ValueError(f'{root} misses {src-reached}')
    print('PASS',root,'imports all',len(reached),'modules transitively')
