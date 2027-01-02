"""Local RC1 Studio. Uploads stay separate from explicit Core requests."""
from http.server import BaseHTTPRequestHandler,ThreadingHTTPServer
from pathlib import Path
import base64,io,json,secrets,sys,tempfile,webbrowser,zipfile
import leandog
ROOT=Path(__file__).resolve().parent
ASSETS={'/':('studio/index.html','text/html; charset=utf-8'),'/app.js':('studio/app.js','text/javascript'),
         '/style.css':('studio/style.css','text/css')}
for name in ('complete','neutral','zero-row','matrix','triangular','lyapunov','growth','axis','poly','rational','interval','roots'):
    ASSETS['/'+name+'.ld']=('Core/examples/'+name+'.ld','application/octet-stream')

def action(d):
    if d.get('op')=='inspect':
        return leandog.inspect_source(base64.b64decode(d['bytes'],validate=True),d['language'])
    if d.get('op')=='worksheet' and set(d)=={'op','bytes','language','states','context'}:
        return leandog.worksheet(base64.b64decode(d['bytes'],validate=True),d['language'],d['states'],context=json.loads(d['context'],object_pairs_hook=leandog.unique))
    if d.get('op')=='compare' and set(d)=={'op','source','model','label','ack','dynamics','target'}:
        source=d['source']
        if source is not None and (source.get('op')!='worksheet' or set(source)!={'op','bytes','language','states','context'}):
            raise ValueError('Require a fresh source snapshot')
        sheet=action(source) if source else None
        review=leandog.compare_model(sheet,d['model'].encode('ascii'),d['label'],dynamics=d['dynamics'],target=d['target'])
        return leandog.acknowledge(review) if d['ack'] is True else review
    if d.get('op')=='verify' and set(d)=={'op','model','label'}:
        with tempfile.TemporaryDirectory() as td:
            folder=Path(td)/'proof'
            receipt=leandog.verify_model(d['model'].encode('ascii'),d['label'],folder)
            buff=io.BytesIO()
            with zipfile.ZipFile(buff,'w',zipfile.ZIP_DEFLATED) as z:
                for p in sorted(folder.iterdir()):z.write(p,p.name)
            return dict(receipt=receipt,archive=base64.b64encode(buff.getvalue()).decode())
    raise ValueError('Unsupported action or extra fields')

def fields(pairs):
    if len(dict(pairs))!=len(pairs):raise ValueError('Duplicate field')
    return dict(pairs)

class Handler(BaseHTTPRequestHandler):
    def reply(self,code,b,kind='application/json'):
        self.send_response(code)
        self.send_header('Content-Type',kind)
        self.send_header('Cache-Control','no-store')
        self.send_header('Content-Security-Policy',"default-src 'self'; frame-ancestors 'none'; object-src 'none'")
        self.send_header('Content-Length',str(len(b)))
        self.end_headers()
        self.wfile.write(b)
    def do_GET(self):
        if self.path not in ASSETS or self.headers.get('Host')!=self.server.address:return self.send_error(404)
        name,kind=ASSETS[self.path]
        self.reply(200,(ROOT/name).read_bytes().replace(b'__SESSION__',self.server.token.encode()),kind)
    def do_POST(self):
        if self.path!='/api' or self.headers.get('Host')!=self.server.address or self.headers.get('X-Session')!=self.server.token:return self.send_error(403)
        try:
            n=int(self.headers.get('Content-Length','0'))
            if not 0<n<=240000:raise ValueError('Check file size')
            result=action(json.loads(self.rfile.read(n),object_pairs_hook=fields))
            self.reply(200,json.dumps(result).encode())
        except Exception as e:self.reply(422,json.dumps(dict(error=str(e)[:500])).encode())

def server():
    h=ThreadingHTTPServer(('127.0.0.1',0),Handler)
    h.address='127.0.0.1:'+str(h.server_port);h.token=secrets.token_urlsafe()
    return h
if __name__=='__main__':
    with server() as h:
        url='http://'+h.address
        print('LeanDog Studio 3.0 RC1 | '+url,flush=True)
        if '--no-browser' not in sys.argv:webbrowser.open(url)
        h.serve_forever()
