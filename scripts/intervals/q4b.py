# Q4: all intervals [x,y] in V_lambda (|lambda|<=MAXL): iso classes; is each iso to a lower interval [0,z] (db mass<=8)?
import sys, pickle, time
from vposet import *
from q23help import explain
from collections import defaultdict, Counter
MAXL=int(sys.argv[1]); t0=time.time()
reps=pickle.load(open('reps9.pkl','rb'))
Vup={}
def getV(lamt):
    if lamt not in Vup:
        up=build_up(bottom_of(lamt)); Vup[lamt]=(up,down_covers(up))
    return Vup[lamt]
def lower_poset(blocks):
    d=len(blocks[0]); lam=[sum(b[i] for b in blocks) for i in range(d)]
    order=sorted([i for i in range(d) if lam[i]],key=lambda i:-lam[i])
    x=tuple(sorted(tuple(b[i] for i in order) for b in blocks)); lamt=tuple(lam[i] for i in order)
    up,dn=getV(lamt); D=lower_interval(x,dn)
    return Poset(list(D),{e:up[e] for e in D})
db=defaultdict(list)
for key,(lam,x,sz) in reps.items():
    p=lower_poset(list(x)); db[wl_hash(p)].append(p)
from q1b import crit  # freeness criterion
rows=[]
for n in range(1,MAXL+1):
  for lam in partitions(n):
    up,dn=getV(lam)
    cls=defaultdict(list)  # hash -> list of (poset, flags)
    nint=0; lowcls=set(); nonfree_notlower=[]
    for x in up:
        U=upper_set(x,up)
        free=crit(x) if len(x)>1 else True
        for y in U:
            D=lower_interval(y,dn)&U
            P=Poset(list(D),{e:up[e] for e in D}); nint+=1
            h=wl_hash(P)
            found=None
            for i,(Q,fl) in enumerate(cls[h]):
                if isomorphic(P,Q): found=i; break
            if found is None:
                # is it a lower interval of some V_nu (db)?
                inlow=any(isomorphic(P,Q) for Q in db.get(h,[]))
                cls[h].append((P,[inlow,free, x==min(up,key=len) and False]))
                if not inlow: nonfree_notlower.append((x,y,free,P.n,len(x)-len(y)))
    ncls=sum(len(v) for v in cls.values())
    nlow=None
    # lower-interval classes in this V
    lh=defaultdict(list)
    for z in up:
        D=lower_interval(z,dn); P=Poset(list(D),{e:up[e] for e in D}); h=wl_hash(P)
        if not any(isomorphic(P,Q) for Q in lh[h]): lh[h].append(P)
    nlow=sum(len(v) for v in lh.values())
    rows.append((lam,len(up),nint,nlow,ncls,len(nonfree_notlower),nonfree_notlower[:3]))
    print(rows[-1][:6], sorted(__import__('collections').Counter(t[4] for t in nonfree_notlower).items()), nonfree_notlower[:1], round(time.time()-t0,1), flush=True)
pickle.dump(rows,open(f'q4_{MAXL}.pkl','wb'))
