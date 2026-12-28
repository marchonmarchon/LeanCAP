"""Recompute row medians and proof totals from the raw logs."""
from pathlib import Path
from statistics import median
import json, sys
base=Path(sys.argv[1] if len(sys.argv)>1 else 'performance')
rows={}
for line in (base/'evaluation.txt').read_text().splitlines():
    key,method,t,unit=line.split()
    if unit!='ns': raise ValueError(line)
    rows.setdefault(key,{}).setdefault(method,[]).append(int(t)/1e6)
for k,v in rows.items():
    a,b=map(median,(v['dense'],v['sparse']))
    print(f'{k} median dense {a:.3f} ms, compressed {b:.3f} ms, speedup {a/b:.2f}x')
stats={d['stage']:d for d in map(json.loads,(base/'measurements.jsonl').read_text().splitlines()) if d['status']==0}
for group,stages in [('RD',['Reaction','RDData','RDTable','RDCells','RDRows','RDFold']),
                     ('B32',['B32Data','B32Table','B32Cells','B32Rows','B32Fold']),
                     ('shared + Bratu cells replay',['ReplayCells']),('reaction replay',['ReplayReaction']),
                     ('Bratu rows and fold replay',['ReplayLarge'])]:
    if not all(x in stats for x in stages):
        continue
    w=sum(stats[x]['wall_s'] for x in stages)
    c=sum(stats[x]['cpu_s'] for x in stages)
    r=max(stats[x]['peak_kib'] for x in stages)/1024**2
    print(f'{group}: stage sum {w:.2f} s wall, {c:.2f} s CPU, peak single-process RSS {r:.2f} GiB')
