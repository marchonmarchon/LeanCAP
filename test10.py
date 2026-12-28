"""Fast negative cases, with no Lean or numerical search dependencies."""
import copy
import json
from pathlib import Path
from cap10 import load, validate, digest, parse, unique, render


def reject(label, f):
    try:
        f()
    except ValueError as exc:
        print('PASS reject',label, str(exc))
        return
    raise AssertionError(label)


c = load('examples10/coupled.fold.json')
validate(c)
assert render(c)==Path('examples10/Coupled.lean').read_text()
reject('duplicate field',lambda:json.loads('{"a":1,"a":1}',object_pairs_hook=unique))
for name, change in [
    ('pivot',lambda d:d.update(pivot=0)),
    ('pivot out of range',lambda d:d.update(pivot=2)),
    ('radius',lambda d:d.update(radius=0)),
    ('oversized radius',lambda d:d.update(radius=2**256)),
    ('center',lambda d:d['center'].__setitem__(0,0)),
    ('matrix',lambda d:d['inverse'].__setitem__(0,[0]*5)),
    ('shape',lambda d:d['inverse'].pop()),
    ('boolean',lambda d:d['center'].__setitem__(0,True)),
    ('schema',lambda d:d.update(schema='future')),
    ('fingerprint',lambda d:d['model'].update(parameter='q',equations=[0,0])),
    ('unsupported field',lambda d:d.update(lean='unchecked'))]:
    d = copy.deepcopy(c)
    change(d)
    reject(name, lambda:validate(d))
for name,key,value in [
    ('zero denominator','equations',[0,'1/0']),
    ('name collision','parameter','x'),
    ('unknown variable','equations',['z',0]),
    ('unsupported op','equations',[['sin','x'],0]),
    ('wrong dimension','equations',[1]),
    ('float','seed',[0.1,0,0]),
    ('bad arity','equations',[['+','x'],0]),
    ('nonintegral exp','equations',[['exp','1/2'],0])]:
    m = dict(c['model'])
    m[key]=value
    reject(name, lambda:parse(m))
for label,e in [('altered equation',0),('exp domain',['exp',3])]:
    d = copy.deepcopy(c)
    d['model']['equations'][1]=e
    d['sha256']=digest(d['model'])
    reject(label,lambda:validate(d))
