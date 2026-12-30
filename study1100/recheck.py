"""Second reader for journal results. No shared extractor or execution of external R."""
import json,sys,re,hashlib,zipfile,io,concurrent.futures
from pathlib import Path
from fractions import Fraction
from urllib.request import urlopen
from urllib.parse import quote


def check(r):
    k,a,b,h,g,pairs,member,zh=r
    def read(name,expected):
        url='https://raw.githubusercontent.com/rjournal/rjournal.github.io/ebcdfa5ed820b6303fea1d59ea669fcd53613aba/articles/'+k+'/'+quote(name)
        for i in range(3):
            try:
                with urlopen(url,timeout=45) as res:
                    data=res.read(25000000)
                if hashlib.sha256(data).hexdigest()!=expected: raise ValueError('digest mismatch '+name)
                return data
            except OSError:
                if i==2: raise
    paper=read(a,h)
    archive=read(b,zh)
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        if z.getinfo(member).file_size>600000: raise ValueError('size limit')
        script=z.read(member)
    if hashlib.sha256(script).hexdigest()!=g: raise ValueError('unmatched script')
    left,right=[raw.decode('utf8',errors='replace').splitlines() for raw in (paper,script)]
    same=[]
    for fn,arg,i,x,j,y in pairs:
        def site(line,value):
            line=line.replace(r'\_','_')
            start=re.search(re.escape(fn)+r'\s*\(',line)
            if not start: raise ValueError((k,fn,arg,'function not located'))
            rest=line[start.end():]
            candidates=re.findall(r'(?<![\w.])'+re.escape(arg)+r'\s*=\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:[Ee][+-]?\d+)?)L?(?![\w.])',rest)
            if not any(Fraction(t)==Fraction(value) for t in candidates):raise ValueError((k,fn,arg,'value not located'))
            # Additional high-specificity check of entire single-line call suffix.
            return re.sub(r'\s+','',rest).rstrip(';')
        u,v=site(left[i-1],x),site(right[j-1],y)
        if u==v and ')' in u and '...' not in u and x==y: same.append([fn,arg,i,j])
    return k,same


def main():
    rows=json.loads(Path(__file__).with_name('pairs.json').read_text(encoding='utf8'))
    assert len(set(r[0] for r in rows))==len(rows)>=50
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results=dict(pool.map(check,rows))
    print('PASS independent source check',len(rows),'papers',sum(len(r[5]) for r in rows),'settings')
    print('SAME_SUFFIX',json.dumps({k:v for k,v in results.items() if v},separators=(',',':')))
    print('PAPERS WITH MATCHED CALL TEXT',sum(bool(v) for v in results.values()))
    if len(sys.argv)>1:
        with open(sys.argv[1],'x') as out:json.dump({k:v for k,v in results.items() if v},out,indent=2)


if __name__=='__main__': main()
