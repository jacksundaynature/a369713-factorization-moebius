# Attach local pieces (incl. partners with fresh colours) to known coincidence parts; test iso vs S and S'.
import itertools, sys, time
from sconj3 import *
from sconj2 import conj_equiv
def e(i): return tuple(1 if j==i else 0 for j in range(4))
u,v,a,b=e(0),e(1),e(2),e(3)
def S(*xs):
    r=(0,0,0,0)
    for x in xs: r=vadd(r,x)
    return r
def emb(t): return (t[0],t[1],0,0)
# coincidence parts R (2D, embedded): u and v present, u,v in one group in some realization
lib=[]
pool=[(x,c) for x in range(2) for c in range(5) if (x,c)!=(0,0)]
for n in range(2,4):
  for ext in itertools.combinations_with_replacement(pool,n):
    WR=[(1,0),(0,1)]+list(ext)
    for P in mset_partitions(tuple(sorted(WR))):
      I=Interval(WR,[vsum(g,2) for g in P])
      if I.coincidence_free or not hyp_weak(I): continue
      lib.append(([emb(t) for t in WR],[emb(vsum(g,2)) for g in P]))
print("library size",len(lib),flush=True)
pieces={
 'u3|u2,u2':   ([u,u,u],[S(u,u,u)], [u]*4,[S(u,u)]*2),
 'u3|ab,ab':   ([u,u,u],[S(u,u,u)], [a,a,b,b],[S(a,b)]*2),
 'u2u2|ab,ab': ([u]*4,[S(u,u)]*2, [a,a,b,b],[S(a,b)]*2),
 'u4|u2,u3':   ([u]*4,[S(u,u,u,u)], [u]*5,[S(u,u),S(u,u,u)]),
 'u2v|u2,uv':  ([u,u,v],[S(u,u,v)], [u,u,u,v],[S(u,u),S(u,v)]),
 'u2v|ab,cb':  ([u,u,v],[S(u,u,v)], [a,b,b,a],[S(a,b),S(a,b)]),
 'u3v|u2,u2v': ([u,u,u,v],[S(u,u,u,v)], [u]*4+[v],[S(u,u),S(u,u,v)]),
 'u3v|uv,u2v': ([u,u,u,v],[S(u,u,u,v)], [u,u,u,v,v],[S(u,v),S(u,u,v)]),
 'u3v|a2,a2u':([u,u,u,v],[S(u,u,u,v)], [a,a,a,a,u],[S(a,a),S(a,a,u)]),
}
t0=time.time(); st=Counter()
for name,(WT,yT,WT2,yT2) in pieces.items():
  for (WR,yR) in lib:
    I1=Interval(WT+WR,yT+yR); I2=Interval(WT2+WR,yT2+yR)
    if not (hyp_weak(I1) and hyp_weak(I2)): continue
    st[name,'tested']+=1
    if len(I1.Z)!=len(I2.Z) or find_iso(I1,I2) is None: continue
    st[name,'iso']+=1
    okS=conj_equiv(conj_data2(I1,'P',False),conj_data2(I2,'P',False))
    okSp=conj_equiv(conj_data2(I1,'P',True),conj_data2(I2,'P',True))
    if not okS: st[name,'S_CE']+=1
    if not okSp:
      st[name,'SPRIME_CE']+=1; print("S' CE",name,len(I1.Z),WR,yR,flush=True)
  print(name,dict((k[1],c) for k,c in st.items() if k[0]==name),round(time.time()-t0,1),flush=True)
bad=[r for r in REWRITE_LOG if not r[5]]
print("rewrites",len(REWRITE_LOG),"not iso",len(bad))

from pc_summary import summary, summary2
summary("libtest.py")
summary2("libtest.py")
