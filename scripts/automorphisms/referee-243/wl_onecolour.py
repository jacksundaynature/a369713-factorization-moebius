# for V_(n): is colour refinement from the rank colouring already discrete? (then Aut = 1)
import sys, time
from vlam import build, refine_pair
for n in range(int(sys.argv[1]), int(sys.argv[2])+1):
    t=time.time()
    e,i,up,dn,rk=build((n,))
    c,_=refine_pair((up,dn),rk,(up,dn),rk)
    print(n,len(e),"discrete" if len(set(c))==len(e) else f"classes {len(set(c))}", f"{time.time()-t:.1f}s",flush=True)
