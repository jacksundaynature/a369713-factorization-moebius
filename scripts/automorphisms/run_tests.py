import time
from vposet import *
for lam in [(1,1),(1,1,1),(1,1,1,1),(1,)*5,(1,)*6,(2,1),(2,2),(4,),(2,1,1)]:
    t=time.time(); el,idx,up,dn,rk=build(lam); o,g=aut_order(up,dn,rk)
    print(lam,len(el),o,G_order(lam),G_image_order(lam,el,idx),round(time.time()-t,2))
