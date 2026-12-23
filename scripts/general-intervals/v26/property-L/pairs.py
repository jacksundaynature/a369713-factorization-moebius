"""(W,y) pairs straight from the definitions (paper 6, Sec. 1). No sum-free assumption anywhere.
realizations: partitions of the multiset W (all classes incl. singletons), grouped by the multiset of sums y.
reduced: no copy of an entry of y can be removed, i.e. for every value v in y some realization has no singleton class of sum v.
sum-free: sigma(g) not in W for every g in M (M = groups of size>=2 inside a class of some realization)."""
import itertools,sys
from collections import defaultdict,Counter
T=lambda s:tuple(sorted(s))
def setparts(n):
    if n==0: yield [];return
    for p in setparts(n-1):
        for i in range(len(p)):
            yield p[:i]+[p[i]+[n-1]]+p[i+1:]
        yield p+[[n-1]]
_SP={}
def sp(n):
    if n not in _SP: _SP[n]=list(setparts(n))
    return _SP[n]
def realizations_by_y(W):
    out=defaultdict(set)
    for p in sp(len(W)):
        R=T(T(W[i] for i in c) for c in p)
        out[T(sum(c) for c in R)].add(R)
    return out
def groups(Rs):
    M=set()
    for R in Rs:
        for c in R:
            for k in range(2,len(c)+1):
                for h in itertools.combinations(c,k): M.add(h)
    return M
def reduced(y,Rs):
    for v in set(y):
        if not any(all(not(len(c)==1 and c[0]==v) for c in R) for R in Rs): return False
    return True
def sumfree(W,M): return not any(sum(g) in set(W) for g in M)
def allpairs(vmax,nmin,nmax):
    for n in range(nmin,nmax+1):
        for W in itertools.combinations_with_replacement(range(1,vmax+1),n):
            for y,Rs in realizations_by_y(W).items():
                if len(y)==n: continue
                if not reduced(y,Rs): continue
                M=groups(Rs)
                yield W,y,Rs,M,sumfree(W,M)
if __name__=="__main__":
    vmax,nmax=int(sys.argv[1]),int(sys.argv[2])
    c=Counter()
    for W,y,Rs,M,sf in allpairs(vmax,2,nmax): c[(len(W),sf)]+=1
    for k in sorted(c): print(k,c[k])
