# parent's check: in a bounded exhaustive range, is a cheap invariant of the diagram Q constant on interval isomorphism classes?
# invariant: (number of realizations, |D|, multiset of (rank, fibre size))   -- necessary for "the interval determines Q"
import sys, itertools
from collections import Counter, defaultdict
import os
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rank4_census.py')).read().split("lo,hi=int")[0])
r,lo,hi=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
def qinv(W,R):
    D=set()
    for rr in R:
        per=[[tuple(sorted(tuple(sorted(b)) for b in p if len(b)>=2)) for p in setparts(c)] for c in rr]
        for combo in itertools.product(*per): D.add(tuple(sorted(g for t in combo for g in t)))
    ev=Counter(); cw=Counter(W)
    for f in D:
        used=Counter(x for g in f for x in g); rest=list((cw-used).elements())
        z=tuple(sorted(rest+[sum(g) for g in f])); ev[z]+=1
    return (len(R),len(D),tuple(sorted(Counter((len(W)-len(z),m) for z,m in ev.items()).items())))
reps=defaultdict(list); cnt=Counter(); bad=0
for n in range(r+1,2*r+1):
    for W in itertools.combinations_with_replacement(range(lo,hi+1),n):
        ys=set()
        for p in setparts(list(W)):
            if len(p)!=n-r or any(len(b)<2 for b in p): continue
            ys.add(tuple(sorted(sum(b) for b in p)))
        for y in ys:
            R=reals(W,y)
            if any(len(c)<2 for rr in R for c in rr): continue
            M=set(g for rr in R for c in rr for m in range(2,len(c)+1) for g in itertools.combinations(c,m))
            if any(sum(g) in W for g in M): continue
            cnt[n]+=1; P=poset(W,R); k=wlkey(P); q=qinv(W,R)
            for ent in reps[k]:
                if iso(P,ent[0]):
                    if ent[2]!=q: bad+=1; print("DIFFERENT INVARIANT",ent[1],ent[2],(W,y),q,flush=True)
                    break
            else: reps[k].append((P,(W,y),q))
    print("blocks",n,"valid",cnt[n],"classes so far",sum(len(v) for v in reps.values()),"mismatches",bad,flush=True)
print("TOTAL rank",r,"values",lo,hi,"valid",sum(cnt.values()),"classes",sum(len(v) for v in reps.values()),"classes with different Q-invariant",bad)
