import sys, collections
exec(open('critpertree.py').read().split("per=collections.Counter(); totcrit=0")[0])
def tree_and_order(C):
    forest=[(v,v) for v in C[0]]; order=[]
    for i in range(len(C)-1):
        y,z=C[i],C[i+1]
        rem=list((Counter(y)-Counter(z)).elements())
        if len(rem)==1: rem=rem*2
        a,b=sorted(rem)
        cand=sorted(forest,key=lambda t:repr(t))
        ta=next(t for t in cand if t[0]==a); forest.remove(ta)
        cand=sorted(forest,key=lambda t:repr(t))
        tb=next(t for t in cand if t[0]==b); forest.remove(tb)
        node=(a+b, tuple(sorted([ta[1],tb[1]],key=repr)))
        forest.append(node); order.append(repr(node))
    return forest[0][1], order
keys=collections.Counter(); keys2=collections.Counter(); tot=0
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
            tot+=1
            t,order=tree_and_order(C)
            srt=sorted(order,key=lambda r:(eval(r)[0],r))
            pos={r:i for i,r in enumerate(srt)}  # assumes distinct reprs
            delayed=frozenset((r,order.count(r)) for i,r in enumerate(order) if i>pos.get(r,i))
            keys[(x,repr(t),delayed)]+=1
            # alternative: descent positions set
            dpos=tuple(i for i in range(len(order)-1) if eval(order[i])[0]>eval(order[i+1])[0])
            keys2[(x,repr(t),dpos,delayed)]+=1
        earlier.append(set(C))
print(K,"critical",tot,"(tree,delayed) collisions",sum(v-1 for v in keys.values() if v>1),"(tree,descent positions) collisions",sum(v-1 for v in keys2.values() if v>1))
