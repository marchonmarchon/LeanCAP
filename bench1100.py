"""Independent real root counts, plus an approximate comparison on the same inputs."""
import time,random,json,statistics
from polynomial1100 import s,partition
import mpmath as mp


def bench():
    rng=random.Random(1100)
    t=s.Symbol('t')
    seen=set()
    records=[]
    def timed(fn):
        start=time.perf_counter_ns()
        try: return fn(),(time.perf_counter_ns()-start)//1000
        except (ValueError,ZeroDivisionError,mp.mp.NoConvergence):
            return None,(time.perf_counter_ns()-start)//1000
    for i in range(1000):
        degree=2+i%5
        while True:
            coeff=(1,)+tuple(rng.randint(-15,15) for _ in range(degree))
            if coeff not in seen: break
        seen.add(coeff)
        poly=s.Poly.from_list(coeff,gens=t,domain='QQ').sqf_part()
        a,ta=timed(lambda:sum(row[2] for row in partition(poly.as_expr(),t)[0]))
        b,tb=timed(lambda:int(poly.count_roots(-s.oo,s.oo)))
        c,tc=timed(lambda:sum(abs(mp.im(x))<1e-9 for x in mp.polyroots(
            list(map(float,poly.all_coeffs())),maxsteps=100)))
        if b is None or (a is not None and a!=b): raise AssertionError((coeff,a,b))
        records.append([coeff,a,b,c,ta,tb,tc])
    print('BENCHMARK',json.dumps({key:{'missing':sum(r[j] is None for r in records),
          'disagree':sum(r[j] is not None and r[j]!=r[2] for r in records),
          'median_us':statistics.median(r[j+3] for r in records)}
          for j,key in enumerate(['Bernstein','Sturm','mpmath'],1)}),flush=True)
    assert sum(r[1] is not None for r in records)>=990
    return records


if __name__=='__main__':
    import sys
    rows=bench()
    if len(sys.argv)>1:
        with open(sys.argv[1],'x') as out:
            json.dump(rows,out)
