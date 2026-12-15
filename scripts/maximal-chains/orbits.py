"""Number of S_lambda-orbits of maximal chains of Pi_n (Burnside), to compare with C(lambda)."""
import sys, json
from itertools import permutations, product
from math import factorial
from functools import lru_cache
from core import partitions

def cycle_types(m):  # partitions of m with class sizes
    for p in partitions(m):
        z=1; 
        from collections import Counter
        for k,c in Counter(p).items(): z*=k**c*factorial(c)
        yield p, factorial(m)//z

def perm_from(lam, types):
    # build a permutation of [n] with given cycle type per colour block
    perm=[]; off=0
    for l,ct in zip(lam,types):
        start=off
        for c in ct:
            cyc=list(range(start,start+c))
            for i,e in enumerate(cyc): perm.append((e,cyc[(i+1)%c]))
            start+=c
        off+=l
    p=[0]*off
    for a,b in perm: p[a]=b
    return p

def fix_count(n, g):
    # count maximal chains bottom->top in Pi_n with all elements g-invariant
    # partitions as frozenset of frozensets
    @lru_cache(None)
    def F(P):
        if len(P)==1: return 1
        bl=list(P); s=0
        for i in range(len(bl)):
            for j in range(i+1,len(bl)):
                Q=[b for k,b in enumerate(bl) if k!=i and k!=j]+[bl[i]|bl[j]]
                Qs=frozenset(Q)
                if frozenset(frozenset(g[e] for e in b) for b in Qs)==Qs:
                    s+=F(Qs)
        return s
    bot=frozenset(frozenset([i]) for i in range(n))
    return F(bot)

def orbits(lam):
    n=sum(lam); tot=0
    for combo in product(*[list(cycle_types(l)) for l in lam]):
        types=[c[0] for c in combo]; mult=1
        for c in combo: mult*=c[1]
        g=perm_from(lam,types)
        tot+=mult*fix_count(n,g)
    den=1
    for l in lam: den*=factorial(l)
    assert tot%den==0
    return tot//den

if __name__=="__main__":
    D={tuple(r['lam']):r['C'] for r in map(json.loads,open('data_Z.jsonl'))}
    for n in range(1,int(sys.argv[1])+1):
        for lam in partitions(n):
            O=orbits(lam); print(n,lam,"C=",D[lam],"orbits=",O,"diff",O-D[lam],flush=True)
