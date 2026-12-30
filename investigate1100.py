"""Compare explicit polynomial ODEs, with source locations and optional parameter bounds."""
import argparse,hashlib,json,re,csv,tempfile
from pathlib import Path
from audit170 import audit,require,number
from reconcile180 import reconcile
from classify import strict


def extract(root,spec,states):
    require(set(spec)=={'file','language','parameters','locator'},'unexpected source fields')
    lang=spec['language']
    require(lang in ('latex','python','r','matlab'),'unsupported language')
    path=(root/spec['file']).resolve()
    require(path.is_relative_to(root.resolve()) and path.is_file() and path.stat().st_size<=1000000,'invalid source file')
    data=path.read_bytes()
    names=spec['parameters']
    require(type(names) is list and len(set(states+names))==len(states+names) and
            all(type(k) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,30}',k) for k in states+names),'invalid identifiers')
    loc={}
    params={}
    eq={}
    for line,raw in enumerate(data.decode('utf8').splitlines(),1):
        a=raw.split('%' if lang in ('latex','matlab') else '#')[0].strip()
        if lang=='latex':
            a=a.strip('$').replace(r'\[','').replace(r'\]','').replace('&','').removesuffix('\\\\').strip()
            a=re.sub(r'\\dot\{([A-Za-z]\w*)\}',r'd\1',a)
        m=re.fullmatch(r'([A-Za-z]\w*)\s*(?:=|<-)\s*(.+)',a.removesuffix(';'))
        if not m: continue
        k,v=m.groups()
        if k not in names and k not in ['d'+s for s in states]:continue
        require(k not in loc,'ambiguous repeated definition '+k)
        loc[k]=line
        if k in names:
            number(v)
            params[k]=v
        else:eq[k[1:]]=v
    require(set(eq)==set(states) and set(params)==set(names),'missing source definitions')
    digest=hashlib.sha256(data).hexdigest()
    part=dict(source=spec['locator']+' SHA256 '+digest,language=lang,
              parameters=params,rhs=[eq[k] for k in states])
    return part,dict(file=spec['file'],locator=spec['locator'],lines=loc,sha256=digest)


def process(path,root,preview):
    d=json.loads(path.read_text(),object_pairs_hook=strict)
    require(d['schema']=='leancap.investigation/1' and set(d)=={'schema','doi','states','point','paper','code','bounds'},'bad study schema')
    a=dict(schema='leancap.audit/1',doi=d['doi'],states=d['states'],point=d['point'])
    provenance={}
    for side,key in [('left','paper'),('right','code')]:
        a[side],provenance[key]=extract(path.parent,d[key],a['states'])
    j=root/'audit.json'
    j.write_text(json.dumps(a,indent=2)+'\n')
    result=audit(j,root/'audit',preview)
    impact=('classification change' if result['classification_changed'] else
            'identical nominal field' if result['equivalent_at_parameters'] else
            'field changed with same local classification')
    summary=dict(id=path.stem,doi=d['doi'],materiality=impact,provenance=provenance,
                 changes=result['parameter_changes'],residual=result['nominal_right_minus_left'],
                 repair='not needed' if result['equivalent_at_parameters'] else 'no adjustment authorized')
    if not result['equivalent_at_parameters'] and d['bounds']:
        vary={}
        for k,v in d['bounds'].items():
            require(k in a['right']['parameters'] and type(v) is list and len(v)==3,'invalid bounds')
            vary[k]=[a['right']['parameters'][k],*v]
        problem=dict(schema='leancap.reconcile/1',source=d['doi'],vary=vary,
                     target=dict(audit=a,adjust='right',tolerance='0'))
        p=root/'problem.json'
        p.write_text(json.dumps(problem,indent=2)+'\n')
        r=reconcile(p,root/'repair',preview)
        summary.update(repair=r['outcome'],nearest=r.get('nearest'))
    return summary


def run(folder,out,preview=False):
    paths=sorted(folder.glob('*.json'))
    require(paths and not out.exists() and not out.resolve().is_relative_to(folder.resolve()),'choose input directory and new external output')
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        root=Path(tmp)/'reports'
        rows=[]
        for p in paths:
            require(re.fullmatch('[A-Za-z0-9_-]+',p.stem),'invalid case filename')
            sub=root/p.stem
            sub.mkdir(parents=True)
            rows.append(process(p,sub,preview))
        status='unverified' if preview else 'Lean replay of model and repair certificates'
        (root/'report.json').write_text(json.dumps(dict(status=status,cases=rows),indent=2)+'\n')
        with (root/'summary.csv').open('w',newline='') as f:
            w=csv.writer(f)
            w.writerow(['id','doi','materiality','repair','verification'])
            for r in rows:w.writerow([r[k] for k in ('id','doi','materiality','repair')]+[status])
        (root/'SHA256SUMS').write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+
            p.relative_to(root).as_posix()+'\n' for p in sorted(root.rglob('*')) if p.is_file()))
        root.rename(out)
    return rows


def main():
    ap=argparse.ArgumentParser(prog='leancap investigate',description=__doc__)
    ap.add_argument('folder',type=Path,help='input directory containing investigation manifests and source files')
    ap.add_argument('output',type=Path)
    ap.add_argument('--preview',action='store_true')
    args=ap.parse_args()
    try: print(json.dumps(run(args.folder,args.output,args.preview),indent=2))
    except (TypeError,ValueError,KeyError,OSError,SyntaxError) as e: ap.error(str(e))
