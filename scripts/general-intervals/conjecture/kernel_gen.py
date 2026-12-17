# attach outside parts to several coincidence cores with non-induced automorphisms; shared token S = any
# sub-multiset (size 1..3) of the core's blocks; compare every pair of S-variants (iso vs S').
import itertools, sys, time
from sconj3 import *
from sconj2 import conj_equiv
NMAX=int(sys.argv[1])
cores=[((1,1,3,3,5),(6,7)),((1,2,2,3,3),(4,7)),((1,3,3,3,5),(6,9)),((2,3,3,3,4),(6,9)),((2,3,3,4,4),(6,10)),((3,3,4,4,5),(8,11)),((3,4,4,4,5),(8,12))]
pool=[(x,y,z) for x in range(2) for y in range(2) for z in range(3) if (x,y,z)!=(0,0,0)]
st=Counter(); t0=time.time()
for (cw,cy) in cores:
  WK=[(0,0,k) for k in cw]; yK=[(0,0,k) for k in cy]
  SH={}
  for r in (1,2,3):
    for t in set(itertools.combinations(sorted(cw),r)):
      SH[t]=[(0,0,k) for k in t]
  seen=set()
  for n in range(0,NMAX+1):
    for E in itertools.combinations_with_replacement(pool,n):
      toks=['S']+list(E)
      for sp in set_partitions(len(toks)):
        groups=[[toks[i] for i in blk] for blk in sp]
        key=(E,tuple(sorted(tuple(sorted(map(str,g))) for g in groups)))
        if key in seen: continue
        seen.add(key); built={}
        for nm,S in SH.items():
          W=WK+S+list(E); y=list(yK)
          for g in groups:
            vs=[]
            for t in g: vs+=(S if t=='S' else [t])
            y.append(vsum(vs,3))
          I=Interval(W,y)
          if I.coincidence_free or not hyp_weak(I): continue
          built[nm]=I
        # bucket by size to avoid hopeless pairs
        bysz=defaultdict(list)
        for nm,I in built.items(): bysz[(len(I.Z),tuple(sorted(I.rank)))].append(nm)
        for ks in bysz.values():
          for p,q in itertools.combinations(ks,2):
            A,B=built[p],built[q]; st['tested']+=1
            iso=find_iso(A,B) is not None
            if iso: st['iso']+=1
            eq=conj_equiv(conj_data2(A,'P',True),conj_data2(B,'P',True))
            if iso and not eq: st['CE=>']+=1; print("S' => CE",cw,cy,p,q,len(A.Z),A.W,A.y,"|",B.W,B.y,flush=True)
            if eq and not iso: st['CE<=']+=1; print("S' <= CE",cw,cy,p,q,len(A.Z),flush=True)
  print("core",cw,cy,dict(st),round(time.time()-t0,1),flush=True)

from pc_summary import summary
summary("kernel_gen.py")
