import sys, itertools, collections
exec(open('mergecancel.py').read().split("ok=bad=0; badex=[]")[0])
def tup(l): return tuple(sorted(l,reverse=True))
rows=[]
for nu,m in MU.items():
    if len(nu)<2 or sum(nu)+2>K: continue
    pred=-sum(MU.get(y,0) for y in bumps(nu) if sum(y)<=K)
    corr=m-pred
    if corr==0: continue
    # candidates: merge a consecutive pair (p,p+1) -> 2p+1 (slack0) or 2p+2 (slack1)
    c=collections.Counter(nu); cands={}
    for p in set(nu):
        if p+1 in c:
            l=list(nu); l.remove(p); l.remove(p+1)
            for sl in (0,1):
                z=tup(l+[2*p+1+sl])
                cands[(p,sl)]=MU.get(z,0) if sum(z)<=K else 0
    rows.append((nu,m,pred,corr,cands))
for r in rows[:14]: print(r)
