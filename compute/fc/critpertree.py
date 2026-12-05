import sys, collections
exec(open('critinc.py').read().split("top=(K,)")[0])
top=(K,)
def canon_tree(C):
    # forest: list of (value, tree)
    forest=[(v,v) for v in C[0]]
    for i in range(len(C)-1):
        y,z=C[i],C[i+1]
        rem=list((Counter(y)-Counter(z)).elements())
        if len(rem)==1: rem=rem*2
        a,b=sorted(rem)
        # pick smallest trees with values a,b
        cand=sorted([t for t in forest],key=lambda t:repr(t))
        ta=next(t for t in cand if t[0]==a); forest.remove(ta)
        cand=sorted([t for t in forest],key=lambda t:repr(t))
        tb=next(t for t in cand if t[0]==b); forest.remove(tb)
        new=(a+b, tuple(sorted([ta[1],tb[1]],key=repr)))
        forest.append(new)
    return forest[0][1]
per=collections.Counter(); totcrit=0
for x in parts(K):
    if len(x)<3 or len(x)>maxb: continue
    ch=bh.maximal_chains(x,top,covers,label)
    n=len(ch[0])-1; interior=list(range(1,n)); earlier=[]
    for C in ch:
        skipped=[]
        for a in interior:
            for b in range(a,n):
                rest=set(C[:a])|set(C[b+1:])
                if any(rest<=E for E in earlier): skipped.append((a,b))
        msi=[I for I in skipped if not any(J!=I and J[0]>=I[0] and J[1]<=I[1] for J in skipped)]
        J=[]; cur=sorted(msi); cov=set()
        while cur:
            cur.sort(); f=cur[0]; J.append(f); cov|=set(range(f[0],f[1]+1))
            new=[(max(I[0],f[1]+1),I[1]) for I in cur[1:] if max(I[0],f[1]+1)<=I[1]]
            cur=[I for I in set(new) if not any(K2!=I and K2[0]>=I[0] and K2[1]<=I[1] for K2 in new)]
        if cov==set(interior):
            per[(x,canon_tree(C))]+=1; totcrit+=1
        earlier.append(set(C))
print(K,"critical",totcrit,"distinct (x,tree)",len(per),"max per tree",max(per.values()),"hist",sorted(collections.Counter(per.values()).items()))
