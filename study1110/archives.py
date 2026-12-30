import urllib.request as req,io,zipfile,json,re,collections,hashlib,html,concurrent.futures,time
def get(url,cap=10**7):
    with req.urlopen(req.Request(url,headers={'User-Agent':'LeanCAP academic reproducibility study (github.com/marchonmarchon/LeanCAP)'}),timeout=25) as r:
        b=r.read(cap+1)
        if len(b)>cap:raise ValueError('size')
        return b
def page(url):return get(url).decode('utf8',errors='replace')

from pathlib import Path
def examine(k):
    j,v,p,y=k.split('-')
    url=f"https://{j}.copernicus.org/articles/{v}/{p}/{y}/{k}.html"
    raw=page(url)
    # Only links in paragraphs explicitly discussing code/data, not the entire bibliography.
    pars=[html.unescape(a) for a in re.findall('<p\\b[^>]*>(.*?)</p>',raw,flags=re.S|re.I)]
    relevant=[p for p in pars if re.search(r'\b(?:code|repository|source files|source model|scripts?|software|model files|configuration files|input files|namelists?)\b',re.sub('<[^>]*>',' ',p),re.I)]
    sections=' '.join(relevant)
    ids=list(dict.fromkeys(re.findall(r'10\.5281/zenodo\.(\d{4,10})',sections,re.I)))
    repos=list(dict.fromkeys(re.findall(r'https?://github.com/([\w.-]+/[\w.-]+)',sections,re.I)))
    return [k,len(relevant),ids[:6],repos[:6]]
def manifest(pair):
    k,record=pair
    try:
        m=json.loads(get('https://zenodo.org/api/records/'+record))
        files=[(f['key'],f['size'],f['checksum']) for f in m['files']]
        return [k,record,m['doi'],m['metadata'].get('resource_type',{}).get('type'),len(files),sum(b for _,b,_ in files),
                hashlib.sha256(json.dumps(sorted(files)).encode()).hexdigest()]
    except Exception as e:return [k,record,str(e)[:60]]
def run(ids):
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        allrows=list(pool.map(examine,ids))
    for row in allrows:print('META',json.dumps(row))
    seen=set()
    for k,n,records,repos in allrows:
        for record in records[:2]:
            if record in seen:continue
            seen.add(record)
            print('ARCHIVE',json.dumps(manifest((k,record))),flush=True)
            time.sleep(1.2)

if __name__=='__main__': run([r['id'] for r in json.loads(Path(__file__).with_name('articles.json').read_text())])
