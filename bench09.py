"""Measure each child process separately on Linux. Pass label and command."""
import sys,time,resource,subprocess,json,os
start=time.monotonic()
status=subprocess.run(sys.argv[2:]).returncode
r=resource.getrusage(resource.RUSAGE_CHILDREN)
record=dict(stage=sys.argv[1],wall_s=round(time.monotonic()-start,3),cpu_s=round(r.ru_utime+r.ru_stime,3),peak_kib=r.ru_maxrss,status=status)
with open(os.environ.get('CAP_LOG','timings.jsonl'),'a') as f:
    print(json.dumps(record),file=f)
sys.exit(status)
