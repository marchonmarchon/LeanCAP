import urllib.request as req,io,zipfile,json,re,collections,hashlib,html,concurrent.futures,time
def get(url,cap=10**7):
    with req.urlopen(req.Request(url,headers={'User-Agent':'LeanCAP academic reproducibility study (github.com/marchonmarchon/LeanCAP)'}),timeout=25) as r:
        b=r.read(cap+1)
        if len(b)>cap:raise ValueError('size')
        return b
def page(url):return get(url).decode('utf8',errors='replace')

from fractions import Fraction
def clean(s):
    return ' '.join(html.unescape(re.sub('<[^>]*>',' ',s)).replace('−','-').split())
def url(k):
    j,v,p,y=k.split('-')
    return f'https://{j}.copernicus.org/articles/{v}/{p}/{y}/{k}.html'
def index(j,v):
    data=page(f'https://{j}.copernicus.org/articles/{v}/')
    keys={f'{j}-{v}-{p}-{y}' for p,y in re.findall(fr'/articles/{v}/([0-9]+)/([0-9]+)/',data)}
    assert len(keys)>0
    return sorted(keys,key=lambda x:int(x.split('-')[2]))
unit=r'(?:seconds?|secs?|s|minutes?|mins?|hours?|hrs?|h|days?|d|years?|yrs?|yr|months?|ms)'
num=r'\d+(?:\.\d+)?'
step=r'(?:time[ -]?steps?|time increments?|integration steps?|temporal resolution|time resolution)'
timing=re.compile(fr'({step})\b[^.;:0-9]{{0,52}}?({num})[ -]*({unit})\b|(?<![.\d-])({num})[ -]*({unit})[ -]+({step})\b',re.I)
dynamics=re.compile(r'\b(?:time integration|dynamical|dynamics|time stepping|advection|prognostic|time evolution|evolution equation|time discretization|numerical integration|time-dependent|differential equations?|integrated (?:for|using|with)|hydrodynamic|transient simulations?|equations of motion|transport equation|wave equation|momentum equation|model integration)\b',re.I)
def inspect(k):
    try:
        htmltext=page(url(k))
        if '10.5194/'+k not in htmltext:return 'missing DOI'
        title=clean(re.search(r'<title[^>]*>(.*?)</title>',htmltext,re.S|re.I)[1])
        pars=[clean(x) for x in re.findall(r'<p\b[^>]*>(.*?)</p>',htmltext,re.S|re.I)]
        terms=sorted(set(v.lower() for p in pars for v in dynamics.findall(p)))
        if not terms:return 'no dynamics'
        evidence=[]
        for i,p in enumerate(pars):
            for m in timing.finditer(p):
                word,n,u=m.group(1,2,3) if m[1] else m.group(6,4,5)
                if not float(n)>0:continue
                snippet=p[max(0,m.start()-44):m.end()+43]
                evidence.append([i,word,n,u,snippet,hashlib.sha256(p.encode()).hexdigest()])
        if not evidence:return 'no step'
        repos=list(dict.fromkeys(re.findall(r'https?://github.com/([\w.-]+/[\w.-]+)',htmltext)))
        repos=[r.rstrip('.') for r in repos if not re.search('MathJax|copernicus|schema.org|bootstrap|jquery|creativecommons',r,re.I)]
        return [k,title,terms[:6],evidence[:6],repos[:6],len(re.findall(r'<math\b',htmltext))]
    except (OSError,ValueError) as e:return 'unavailable '+str(e)[:65]
def run():
    result=[]
    for j,v in [('npg',31),('npg',30),('npg',29),('gmd',17),('gmd',16),('gmd',15),('gmd',14)]:
        keys=index(j,v)
        print('VOLUME',j,v,len(keys),flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            for i in range(0,len(keys),12):
                for k,a in zip(keys[i:i+12],pool.map(inspect,keys[i:i+12])):
                    if type(a)==list:
                        print('HIT',json.dumps(a,separators=(',',':')),flush=True)
                        result.append(a)
                    else: print('SKIP',k,a)
                if len(result)>=162:return
                time.sleep(1)
if __name__=='__main__':
    assert timing.search('time step of 2 s') and dynamics.search('dynamics')
    run()
