from vposet import build, aut_order
from method_b import all_autos
import sys
for n in range(1,int(sys.argv[1])+1):
    el,idx,up,dn,rk=build((n,))
    a,_=aut_order(up,dn,rk)
    b=len(all_autos(up,dn,rk)) if n<=16 else None
    print(n,len(el),a,b,flush=True)
