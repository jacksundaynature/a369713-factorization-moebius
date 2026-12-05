"""Collision test for key (tree, descent positions, delayed set), replicating inject.py exactly,
applied to the critical chains dumped by bhc4 (DUMP file: 'C p0 p1 ... pn', partitions comma-separated)."""
import sys, collections
from collections import Counter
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
def key(C):
    t,order=tree_and_order(C)
    srt=sorted(order,key=lambda r:(eval(r)[0],r))
    pos={r:i for i,r in enumerate(srt)}
    delayed=frozenset((r,order.count(r)) for i,r in enumerate(order) if i>pos.get(r,i))
    dpos=tuple(i for i in range(len(order)-1) if eval(order[i])[0]>eval(order[i+1])[0])
    return (C[0],repr(t),dpos,delayed)
if __name__=="__main__":
    maxb=int(sys.argv[2]) if len(sys.argv)>2 else 999
    keys=collections.defaultdict(list); tot=0
    for l in open(sys.argv[1]):
        f=l.split()[1:]; C=[tuple(map(int,p.split(','))) for p in f]
        if len(C[0])<3 or len(C[0])>maxb: continue
        tot+=1; keys[key(C)].append(C)
    col=[v for v in keys.values() if len(v)>1]
    print(sys.argv[1],"maxparts",maxb,"critical",tot,"collisions",sum(len(v)-1 for v in col))
    if col:
        v=min(col,key=lambda v:(len(v[0][0]),sum(v[0][0]),str(v)))
        print("smallest colliding pair:"); [print("  ",' > '.join(','.join(map(str,p)) for p in C)) for C in v[:2]]
