# independent check of the reported counterexample (parent), from the definitions
import itertools, sys
from collections import Counter
W=[38,38,40,43,70,76,77,114,116,116,116,118,119,155]; y=[154,194,234,306,348]; u=116; k=3
def reals(W,y):
    # partitions of the multiset W into classes whose sums are the multiset y; returns set of sorted tuples of sorted tuples
    out=set(); W=sorted(W); ys=sorted(y)
    def rec(rem, targets, acc):
        if not targets:
            if not rem: out.add(tuple(sorted(acc)))
            return
        t=targets[0]; seen=set()
        # choose submultiset of rem with sum t
        def sub(i, cur, s):
            if s==t:
                key=tuple(cur)
                if key in seen: return
                seen.add(key)
                r=list(rem)
                for x in cur: r.remove(x)
                rec(r, targets[1:], acc+[key]); return
            if s>t or i>=len(rem): return
            sub(i+1, cur+[rem[i]], s+rem[i])
            j=i+1
            while j<len(rem) and rem[j]==rem[i]: j+=1
            sub(j, cur, s)
        if rem: sub(0,[],0)
    rec(W, ys, []); return out
def groups(R):
    M=set()
    for r in R:
        for c in r:
            for n in range(2,len(c)+1):
                for g in itertools.combinations(c,n): M.add(tuple(sorted(g)))
    return M
def setparts(c):
    c=list(c)
    if not c: yield []; return
    f=c[0]
    for n in range(len(c)):
        for rest in itertools.combinations(range(1,len(c)),n):
            blk=[f]+[c[i] for i in rest]; other=[c[i] for i in range(1,len(c)) if i not in rest]
            for p in setparts(other): yield [blk]+p
def size(R):
    Z=set()
    for r in R:
        per=[set(tuple(sorted(sum(b) for b in p)) for p in setparts(c)) for c in r]
        for combo in itertools.product(*per):
            Z.add(tuple(sorted(x for t in combo for x in t)))
    return len(Z)
R=reals(W,y); M=groups(R)
print("realizations of y:",len(R)); [print("  ",r) for r in R]
print("sum-free:", all(sum(g) not in W for g in M), "|M| =",len(M))
G=(u,)*k
print("(C1):", all(G in r and all(c.count(u)<=1 for c in r if c!=G) for r in R))
typeG=[g for g in M if set(g)=={u}]
print("(C2):", all(sum(g)!=sum(h) for g in typeG for h in M if set(h)!={u}))
print("reduced:", all(any(sum(c)==t and len(c)>=2 for r in R for c in r) for t in y))
W2=W+[u]; y2=[t for t in y if t!=3*u]+[2*u,2*u]
R2=reals(W2,y2); print("realizations of y':",len(R2))
for r in R2: print("  ",r, "standard" if r.count((u,u))==2 else "NON-STANDARD")
M2=groups(R2); print("sum-free':", all(sum(g) not in W2 for g in M2))
print("sizes:", size(R), size(R2))
