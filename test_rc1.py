"""Audit 31 acceptance tests against the public CLI and both Python readers."""
import json, subprocess, sys, tempfile, unittest
from pathlib import Path
import leandog as ld
from leandog.backward import reconstruct

class ReleaseTests(unittest.TestCase):
    def setUp(self):
        d=tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.base=Path(d.name)
        self.ctx={'profile':'time-first'}
        self.src='def f(t,u):\n    (x,)=u\n    return [-x+x**3]'
        self.model='R 1 0 1 : x 1 x 1 * x 1 * c -1 1 x 1 * +'
        self.files={'field.py':self.src,'a.ld':self.model,'params':'{}','ctx':json.dumps(self.ctx)}
        for p in ['0','1']:
            self.files[p]=json.dumps(dict(locator='Example 4',point=[p],states=['x'],parameters={}))
        for path,value in self.files.items(): (self.base/path).write_text(value)
    def cli(self,*args):
        # Inherit the active package, whether from an installed wheel or the source tree.
        return subprocess.run([sys.executable,*(['-I'] if sys.flags.isolated else []),'-m','leandog','review',str(self.base/'a.ld'),'stable',*args,
            'python',str(self.base/'field.py'),'x','--context',str(self.base/'ctx')],capture_output=True,text=True,timeout=60)
    def reject(self,*args):
        p=self.cli(*map(str,args))
        self.assertNotEqual(p.returncode,0,p.stdout[:90])
        self.assertEqual(p.stdout,'')
        self.assertIn('No verdict',p.stderr)
    def test_duplicate(self):
        for opt,a,b in [('--dynamics','discrete','continuous'),('--target',self.base/'0',self.base/'1')]:
            for x,y in [(a,b),(b,a),(a,a)]:
                with self.subTest(flag=opt,first=x,last=y):self.reject(opt,x,opt,y)
        self.reject('--context',self.base/'ctx')
        self.reject('--parameters',self.base/'params','--parameters',self.base/'params')
        self.reject('--target',self.base/'absent','--target',self.base/'0')
    def test_target_shape(self):
        for val in ['null','[]','{}','false','"text"','{"point":[]}','{"locator":"a","locator":"b"}',
                    '{"locator":"X","states":["x"],"point":null,"parameters":{}}']:
            (self.base/'bad').write_text(val)
            with self.subTest(val=val):self.reject('--dynamics','continuous','--target',self.base/'bad')
    def test_normal(self):
        for args,expected in [((),'blocked'),(('--dynamics','continuous'),'structural match'),
           (('--dynamics','continuous','--target',str(self.base/'0')),'structural match'),
           (('--dynamics','continuous','--target',str(self.base/'1')),'blocked')]:
            p=self.cli(*args)
            self.assertEqual(p.returncode,0,p.stderr)
            self.assertEqual(json.loads(p.stdout)['comparison'],expected)
    def test_unpack(self):
        for form in ['x,','x, ','(x,)','[x]']:
            src=self.src.replace('(x,)',form).encode()
            with self.subTest(form=form):
                w=ld.worksheet(src,'python',['x'],context=self.ctx)
                self.assertEqual(ld.compare_model(w,self.model.encode(),'stable',dynamics='continuous')['comparison'],'structural match')
                self.assertEqual(reconstruct(src,['x'],self.ctx)[0],[w['equations'][0]['tree']])
        for bad in ['x','x,,','x,y','*x,','x, y, z']:
            with self.assertRaises(ValueError):
                ld.worksheet(self.src.replace('(x,)',bad).encode(),'python',['x'],context=self.ctx)
        src=b'def f(t,u):\n x,y,=u\n return [-x,-y]'
        ld.worksheet(src,'python',['x','y'],context=self.ctx)
if __name__=='__main__':unittest.main(verbosity=2)
