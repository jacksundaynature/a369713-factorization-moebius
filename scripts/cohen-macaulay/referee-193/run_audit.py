import engine as E
import os, signal, time, resource, sys
start=time.monotonic()
def guard(signum,frame):
 rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
 if rss>3*1024**3 or time.monotonic()-start>1100:
  print('RESOURCE STOP',rss,time.monotonic()-start,flush=True); raise SystemExit(2)
 signal.alarm(2)
signal.signal(signal.SIGALRM,guard); signal.alarm(2)
shape=tuple(map(int,sys.argv[1].split(',')))
E.audit(shape,sys.argv[2])
