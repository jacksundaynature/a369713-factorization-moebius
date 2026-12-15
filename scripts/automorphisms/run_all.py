import sys,time,json
from vposet import *
N=int(sys.argv[1]); out=open(sys.argv[2],'w')
for n in range(1,N+1):
    for lam in partitions_of(n):
        t=time.time(); el,idx,up,dn,rk=build(lam)
        o,g=aut_order(up,dn,rk)
        gi=G_image_order(lam,el,idx)
        rec=dict(lam=lam,size=len(el),aut=o,G=G_order(lam),Gimg=gi,sec=round(time.time()-t,1))
        out.write(json.dumps(rec)+"\n"); out.flush()
