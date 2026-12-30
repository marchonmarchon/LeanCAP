import re,sys,json,subprocess,tempfile,hashlib,concurrent.futures
from pathlib import Path
from fractions import Fraction
from urllib.request import urlopen
def sample(pair):
    repo,step=pair
    assert re.fullmatch(r'[\w.-]+/[\w.-]+',repo)
    with tempfile.TemporaryDirectory() as td:
        def git(*args):
            return subprocess.check_output(['git','-C',td,*args],timeout=70,stderr=subprocess.DEVNULL)
        git('init','-q')
        git('fetch','--depth=1','--filter=blob:none','https://github.com/'+repo+'.git','HEAD')
        sha=git('rev-parse','FETCH_HEAD').decode().strip()
        paths=git('ls-tree','-r','--name-only',sha).decode().splitlines()
        pts=[x for x in paths if re.fullmatch(r'[\w./-]+\.(?:in|f90|F90|nml|cfg|py|m|jl|R|toml|yaml|yml|ini|conf|txt|param)',x)]
        pts.sort(key=lambda p:(not re.search('time|par[am]|config|case|example|namelist|settings|input|model',p,re.I),p.count('/'),len(p)))
        found=[]
        for path in pts[:15]:
            try:
                with urlopen(f'https://raw.githubusercontent.com/{repo}/{sha}/{path}',timeout=10) as res:
                    b=res.read(250001)
                if len(b)>250000:continue
            except Exception: continue
            for i,line in enumerate(b.decode('utf8','replace').splitlines(),1):
                a=re.search(r'(?i)\b(dt|del_?t|delta_?t|time_?step|dt_?\w{1,10}|lsynctime|tstep|timeStepSize)\s*[:=]\s*(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*(?:$|[;,#%!])',line)
                if a and not line.strip().startswith(('#','!','%','//')):
                    found.append([path,i,a[1],a[2],hashlib.sha256(b).hexdigest()])
            if len(found)>4:break
        return [repo,sha,len(pts),found[:6]]
def job(p):
    try:print('SOURCE',json.dumps(sample(p)),flush=True)
    except Exception as e: print('UNAVAILABLE',p[0],type(e).__name__)
def main(rows):
    targets={r['repos'][0]:r['step'] for r in rows if r['repos']}
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:list(pool.map(job,targets.items()))

if __name__=='__main__': main(json.loads(Path(__file__).with_name('articles.json').read_text()))
