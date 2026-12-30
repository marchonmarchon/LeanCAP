import urllib.request as req,io,zipfile,json,re,collections
rev='ebcdfa5ed820b6303fea1d59ea669fcd53613aba'
base='https://raw.githubusercontent.com/rjournal/rjournal.github.io/'+rev+'/articles/'
def get(url):
    with req.urlopen(url,timeout=35) as f: return f.read()

import hashlib,concurrent.futures,urllib.parse,os
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
# Numeric settings inside the same named call. No execution of untrusted scripts.
num=r'[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][-+]?\d+)?'
name=r'[A-Za-z.][A-Za-z0-9._]*'
ignore=set('text legend lines points plot par axis title hist set.seed setwd abline c print head tail options matrix library round format cat paste paste0 rep seq rm list data.frame png pdf plot.new table summary grid rasterImage barplot rgb image sprintf layout qplot ggplot str theme geom_point geom_line geom_text ggtitle geom_histogram plot.new boxplot dev.off as.numeric as.integer as.factor setNames RColorBrewer Sys.sleep'.split())
skip=set('width height digits seed col pch lty lwd xlim ylim size cex alpha.outer bg cex.axis cex.lab cex.main las type font fig.width fig.height dpi echo eval fig.align breaks mar mfrow nrow ncol main page palette angle line pos adj mgp xlab ylab'.split())

def extract(raw):
    lines=raw.decode('utf-8',errors='replace').splitlines()
    hits=defaultdict(list)
    for no,line in enumerate(lines,1):
        if line.lstrip().startswith(('%','#')): continue
        line=re.sub(r'"[^"]*"|\'[^\']*\'','""',line.replace(r'\_','_')).split('#')[0]
        if '%' in line and '%>%' not in line: line=line.split('%')[0]
        # Ignore nested argument lists while retaining their own calls.
        stack=[]
        for m in re.finditer(r'('+name+r')\s*\(|[(),]|('+name+r')\s*=(?!=)\s*('+num+r')L?(?=\s*[,)]|\s*$)',line):
            if m.group(1): stack.append(m.group(1))
            elif m[0]=='(': stack.append('')
            elif m[0]==')':
                if stack: stack.pop()
            elif m.group(2) and stack:
                fn,key=stack[-1],m.group(2)
                if not fn or fn in {'function','element_text','infobar','pdfDisplay','apply','new','unit'} or fn in ignore or key in skip or fn.startswith(('plot','geom_','theme','scale_','grid.')): continue
                if len(m[3])>24 or ('e' in m[3].lower() and abs(int(m[3].lower().split('e')[1]))>50):continue
                hits[fn,key].append((no,str(F(m[3]))))
    return hits

def compare(id,tex,code,a,b):
    pa,pb=extract(a),extract(b)
    pairs=[]
    for fn,key in sorted(pa.keys()&pb.keys()):
        x,y=pa[fn,key],pb[fn,key]
        if len(x)!=1 or len(y)!=1:continue
        pairs.append([fn,key,*x[0],*y[0]])
    if pairs:
        return [id,tex,code,hashlib.sha256(a).hexdigest(),hashlib.sha256(b).hexdigest(),pairs]

def inventory():
    import subprocess,tempfile
    with tempfile.TemporaryDirectory() as td:
        def git(*args): return subprocess.check_output(['git','-C',td,*args])
        git('init','-q')
        git('fetch','--filter=blob:none','--depth=1','https://github.com/rjournal/rjournal.github.io.git',rev)
        paths=git('ls-tree','-r','-z','--name-only',rev,'articles').decode().split(chr(0))
    index=defaultdict(lambda:[[],[]])
    for path in paths:
        if not re.fullmatch(r'articles/RJ-20\d\d-\d{3}/[^/]+\.(?:tex|zip)',path):continue
        _,k,p=path.split('/')
        if p.lower() in ('rjwrapper.tex','preamble.tex','readme.r'):continue
        index[k][int(p.endswith('.zip'))].append(p)
    return [(k,min(a,key=lambda t:(t.startswith('RJ-'),t)),min(b)) for k,(a,b) in sorted(index.items(),reverse=True) if a and len(b)==1 and 'RJ-2017'<=k<'RJ-2027']

def fetch(row):
    k,a,b=row[:3]
    def source(p):
        for attempt in range(3):
            try:return get(base+k+'/'+urllib.parse.quote(p))
            except Exception:
                if attempt==2:raise
    paper=source(a)
    data=source(b)
    if len(data)>20000000:return
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        files=[p for p in z.infolist() if p.filename.lower().endswith('.r') and
               '__MACOSX' not in p.filename and p.file_size<=600000 and 'readme' not in p.filename.lower()]
        if not files:return
        r=min(files,key=lambda p:(Path(p.filename).stem.lower()!=Path(a).stem.lower(),-p.file_size,p.filename))
        hit=compare(k,a,b,paper,z.read(r))
        if hit:return hit+[r.filename,hashlib.sha256(data).hexdigest()]

def screen():
    rows=inventory()
    print('UNIVERSE',len(rows),flush=True)
    count=0
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        for start in range(0,len(rows),10):
            for row,f in zip(rows[start:start+10],[pool.submit(fetch,r) for r in rows[start:start+10]]):
                try: result=f.result()
                except Exception as e:
                    print('FAILED',row[0],type(e).__name__);continue
                if result:
                    print('DATA',json.dumps(result,separators=(',',':')),flush=True)
                    count+=1
                else:print('NONE',row[0])

    print('TOTAL',count)


if __name__=='__main__':screen()
