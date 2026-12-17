# Kernel K: W={a,b,c,c,c}, a+b=2c, y={2c,3c} (non-induced automorphisms). Attach an outside part that shares
# S in {ab, ac, bc, cc, a, b, c} (one token inside one group of the outside part) and compare variants.
import itertools, sys, time
from sconj3 import *
from sconj2 import conj_equiv
NMAX=int(sys.argv[1]); ZM=int(sys.argv[2]) if len(sys.argv)>2 else 2
a,b,c=(0,0,3),(0,0,5),(0,0,4)
WK=[a,b,c,c,c]; yK=[(0,0,8),(0,0,12)]
K=Interval(WK,yK); print("kernel |Z|",len(K.Z),"weakSF",hyp_weak(K),"auts",len(find_iso(K,K,want_all=True)),flush=True)
pool=[(x,y,z) for x in range(2) for y in range(2) for z in range(ZM+1) if (x,y,z)!=(0,0,0)]
SH={'aaab':[a,a,a,b],'aaac':[a,a,a,c],'bbba':[b,b,b,a],'bbbc':[b,b,b,c],'ccca':[c,c,c,a],'cccb':[c,c,c,b],'aab':[a,a,b],'aac':[a,a,c],'abc':[a,b,c],'acc':[a,c,c]}
pairs=list(itertools.combinations(sorted(SH),2))
st=Counter(); t0=time.time(); seen=set()
for n in range(0,NMAX+1):
  for E in itertools.combinations_with_replacement(pool,n):
    toks=['S']+list(E)
    for sp in set_partitions(len(toks)):
      groups=[[toks[i] for i in blk] for blk in sp]
      key=(E,tuple(sorted(tuple(sorted(map(str,g))) for g in groups)))
      if key in seen: continue
      seen.add(key)
      built={}
      for nm,S in SH.items():
        W=WK+S+list(E); y=list(yK)
        for g in groups:
          vs=[]
          for t in g: vs+= (S if t=='S' else [t])
          y.append(vsum(vs,3))
        I=Interval(W,y)
        if I.coincidence_free or not hyp_weak(I): continue
        built[nm]=I
      for (p,q) in pairs:
        if p in built and q in built:
          A,B=built[p],built[q]; st['tested']+=1
          iso=len(A.Z)==len(B.Z) and find_iso(A,B) is not None
          if iso: st['iso',p,q]+=1
          if iso or (len(A.Z)==len(B.Z) and sorted(A.rank)==sorted(B.rank)):
            eq=conj_equiv(conj_data2(A,'P',True),conj_data2(B,'P',True))
          else: eq=False
          if iso and not eq:
            st['CE=>']+=1; print("S' => CE",p,q,len(A.Z),A.W,A.y,"|",B.W,B.y,flush=True)
          if eq and not iso:
            st['CE<=']+=1; print("S' <= CE",p,q,len(A.Z),A.W,A.y,"|",B.W,B.y,flush=True)
  print("n",n,dict(st),round(time.time()-t0,1),flush=True)

from pc_summary import summary
summary("kernel2.py")
