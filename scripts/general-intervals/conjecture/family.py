# Glue local pieces (Theorem 4.1 partners / R2 / product rule) onto a coincidence part sharing {u,v} (or {u}).
# Reports: iso pairs where S' (P-factors, weak SF) finds no psi; rewrites that are applied but not iso.
import itertools, sys, time
from sconj3 import *
from sconj2 import conj_equiv
u=(1,0); v=(0,1)
def s(*xs):
    r=(0,0)
    for x in xs: r=vadd(r,x)
    return r
P = {
 'R2_u3v':   ([u,u,u,v],[s(u,u,u,v)], [u,u,u,u,v],[s(u,u),s(u,u,v)]),
 'u3v_uv':   ([u,u,u,v],[s(u,u,u,v)], [u,u,u,v,v],[s(u,v),s(u,u,v)]),
 'R2_u4v':   ([u,u,u,u,v],[s(u,u,u,u,v)], [u]*5+[v],[s(u,u),s(u,u,u,v)]),
 'R2_u4':    ([u]*4,[s(u,u,u,u)], [u]*5,[s(u,u),s(u,u,u)]),
 'R2_u3':    ([u]*3,[s(u,u,u)], [u]*4,[s(u,u),s(u,u)]),
 'prod_u2v': ([u,u,v],[s(u,u,v)], [u,u,u,v],[s(u,u),s(u,v)]),
 'u2v_u2':   ([u,u,v,u,u],[s(u,u,v),s(u,u)], [u,v,v,v],[s(u,v,v,v)]),
}
NMAX=int(sys.argv[1]); names=sys.argv[2].split(',') if len(sys.argv)>2 else list(P)
pool=[(a,c) for a in range(2) for c in range(5) if (a,c)!=(0,0)]
t0=time.time(); stats=Counter()
for name in names:
  WT,yT,WT2,yT2=P[name]
  shared=[u,v] if v in WT else [u]
  for n in range(1,NMAX+1):
    for ext in itertools.combinations_with_replacement(pool,n):
      WR=shared+list(ext); ys=set()
      for Pp in mset_partitions(tuple(sorted(WR))):
        if len(shared)==1 or any(u in g and v in g for g in Pp):
          ys.add(tuple(sorted(vsum(g,2) for g in Pp)))
      for yR in sorted(ys):
        I1=Interval(WT+WR,yT+list(yR))
        if I1.coincidence_free or not hyp_weak(I1): continue
        I2=Interval(WT2+WR,yT2+list(yR))
        if not hyp_weak(I2): continue
        stats[name,'tested']+=1
        iso = len(I1.Z)==len(I2.Z) and find_iso(I1,I2) is not None
        if not iso: continue
        stats[name,'iso']+=1
        st = hyp_strong(I1) and hyp_strong(I2)
        if not conj_equiv(conj_data2(I1,'P',False),conj_data2(I2,'P',False)):
          stats[name,'S_CE']+=1
          if not st:
            stats[name,"S_CE_weakSF_only"]+=1; print("S CE weak-only",name,len(I1.Z),ext,yR,flush=True)
        if conj_equiv(conj_data2(I1,'P',True),conj_data2(I2,'P',True)): 
          stats[name,'Sprime_ok']+=1; continue
        stats[name,'SPRIME_CE']+=1
        print("S' CE",name,len(I1.Z),len(WT+WR),ext,yR,"strongSF",hyp_strong(I1) and hyp_strong(I2),flush=True)
    print(name,"n",n,dict((k[1],c) for k,c in stats.items() if k[0]==name),round(time.time()-t0,1),flush=True)
bad=[r for r in REWRITE_LOG if not r[5]]
print("rewrites",len(REWRITE_LOG),"not iso",len(bad)); [print(" BAD",r) for r in bad[:5]]

from pc_summary import summary, summary2
summary("family.py")
summary2("family.py")
