"""cross-check candidates2 against brute-force candidates on small (r,a)"""
import time
from lib266 import *
for r in range(1,6):
    for a in range(1,4):
        if r>=5 and a>=3: continue
        t0=time.time(); A=candidates(r,a,2*a); t1=time.time(); B=candidates2(r,a,2*a); t2=time.time()
        print(r,a,len(A),len(B),A==B,'%.1f %.1f'%(t1-t0,t2-t1),flush=True)
