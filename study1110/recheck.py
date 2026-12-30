"""Re-read article locations, numerical settings and method reporting."""
import json,re,sys,time,html,hashlib,concurrent.futures,urllib.request
from pathlib import Path
from fractions import Fraction
def loadurl(url):
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers={'User-Agent':'LeanCAP research recheck github.com/marchonmarchon/LeanCAP'}),timeout=30) as f:
                return f.read(10000000)
        except OSError:
            if attempt==2:raise
            time.sleep(2)
def evidence(r):
    j,v,p,y=r['id'].split('-')
    url=f"https://{j}.copernicus.org/articles/{v}/{p}/{y}/{r['id']}.html"
    raw=loadurl(url).decode('utf8','replace')
    assert r['doi']=='10.5194/'+r['id'] and r['doi'] in raw
    paragraphs=[]
    for item in re.split(r'<p(?:\s[^>]*)?>',raw,flags=re.I)[1:]:
        txt=item.split('</p>',1)[0]
        paragraphs.append(' '.join(html.unescape(re.sub('<[^>]*>',' ',txt)).replace('−','-').split()))
    found=[v for v in paragraphs if hashlib.sha256(v.encode()).hexdigest()==r['sha256']]
    if not found:raise ValueError('paragraph digest mismatch '+r['id'])
    text=found[0]
    assert re.search(r'\btime[ -]?steps?\b|\bintegration steps?\b',text,re.I)
    assert re.search(r'(?<![.\d])'+re.escape(r['step'])+r'[ -]*'+r['unit']+r'\b',text,re.I),r['id']
    body='\n'.join(paragraphs)
    def match(p):return int(bool(re.search(p,body,re.I)))
    n=Fraction(r['step'])
    scale={'s':1,'min':60,'h':3600,'d':86400}.get(r['unit'])
    ticks=Fraction(86400)/(n*scale) if scale else None
    return [r['doi'],r['step'],r['unit'],str(ticks) if ticks else 'calendar',
            match(r'\bCFL\b|Courant.{0,6}Friedrichs|Courant number'),
            match(r'Runge.{0,6}Kutta|Euler (?:scheme|method)|Crank.{0,5}Nicolson|leap[ -]?frog|Adams.{0,6}Bashforth'),
            match(r'(time[ -]?step|temporal resolution)[^\n]{0,80}(sensitiv|convergen|stability)|(sensitiv|convergen|stability)[^\n]{0,80}(time[ -]?step|temporal resolution)'),
            int(bool(r['repos'])),url]
def run(rows):
    assert len(set(r['doi'] for r in rows))==len(rows)==100
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(evidence,rows))
    for row in results:print('EVIDENCE',json.dumps(row,separators=(',',':')))
    print('PASS independent 100',*[sum(r[i] for r in results) for i in range(4,8)])
    return results

def verify():
    root=Path(__file__).parent
    rows=json.loads((root/'articles.json').read_text())
    results=run(rows)
    assert results==json.loads((root/'evidence.json').read_text())
    assert [','.join(map(str,r)) for r in results]==(root/'papers.csv').read_text().splitlines()[1:]
    sources=json.loads((root/'sources.json').read_text())
    assert set(s[0] for s in sources)=={r['repos'][0] for r in rows if r['repos']}
    seen={}
    for repo,rev,n,hits in sources:
        for path,line,name,v,digest in hits:
            url=f'https://raw.githubusercontent.com/{repo}/{rev}/{path}'
            if url not in seen:seen[url]=loadurl(url)
            assert hashlib.sha256(seen[url]).hexdigest()==digest
            site=seen[url].decode('utf8','replace').splitlines()[line-1]
            assert name in site and v in site
    print('PASS source hashes',len(seen),'files')

if __name__=='__main__':verify()
