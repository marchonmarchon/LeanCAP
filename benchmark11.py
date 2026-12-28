"""Measure direct versus cached chart proofs. Timer surrounds only Lean replay'."""
from cap11 import emit,load,ROOT
from pathlib import Path
from statistics import median
import tempfile, time, subprocess, os, json

def bench(c):
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)
        env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([d,str(ROOT)]+[os.path.abspath(p) for p in env.get('LEAN_PATH','').split(os.pathsep) if p])
        env['ELAN_TOOLCHAIN']=(ROOT/'lean-toolchain').read_text().strip()
        def lean(*args):
            return subprocess.check_output(['lean','-j1','-s','65536',*args],env=env,cwd=d,text=True)
        for mode in ('direct','cached'):
            src=emit(c,mode=='cached',bench=True)
            (path/'Generated.lean').write_text(src)
            start=time.perf_counter()
            try:
                lean('-o',mode+'.olean','Generated.lean')
            except subprocess.CalledProcessError as e:
                print(e.stdout)
                raise
            print(json.dumps(dict(method=mode,compile_s=round(time.perf_counter()-start,3),
                                  bytes=len(src.encode()))),flush=True)
        times={'direct':[],'cached':[]}
        for mode in ('direct','cached','cached','direct'):
            (path/'Generated.olean').write_bytes((path/(mode+'.olean')).read_bytes())
            log=lean('--run',str(ROOT/'TimeAtlas.lean'))
            assert 'PASS: 1 modules' in log
            ns=int(log.split('kernel_ns ')[1].split()[0])
            times[mode].append(ns)
            print(json.dumps(dict(method=mode,kernel_ns=ns)),flush=True)
        print(json.dumps(dict(speedup=median(times['direct'])/median(times['cached']))))

if __name__=='__main__':
    bench(load('examples11/coupled.path.json'))
