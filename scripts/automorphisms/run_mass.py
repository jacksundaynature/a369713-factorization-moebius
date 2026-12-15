import sys,time,json
from vposet import *
n=int(sys.argv[1]); maxones=int(sys.argv[2]); out=open(sys.argv[3],'w')
for lam in sorted(partitions_of(n), key=lambda l: l.count(1)):
    if lam.count(1)>maxones: out.write(json.dumps(dict(lam=lam,skipped=True))+"\n"); continue
    t=time.time(); el,idx,up,dn,rk=build(lam)
    o,g=aut_order(up,dn,rk)
    gi=G_image_order(lam,el,idx)
    out.write(json.dumps(dict(lam=lam,size=len(el),aut=o,G=G_order(lam),Gimg=gi,sec=round(time.time()-t,1)))+"\n"); out.flush()
