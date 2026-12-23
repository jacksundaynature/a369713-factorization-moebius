# definitions only (no import of the enumeration code): interval [W,y], atoms, lower intervals, isomorphisms
import sys
from collections import Counter,defaultdict
from itertools import combinations
sys.setrecursionlimit(10000)
_src=open('indep.py').read().split('P=[(')[0]
exec(_src)                                   # interval, reals, graph (my definitions-only code of 12/22)
def sumfree_reduced(W,y):
    R=reals(W,y)
    if not R: return False
    M=set()
    for r in R:
        for C in r:
            for k in range(2,len(C)+1):
                for g in combinations(C,k): M.add(g)
    sW=set(W)
    if any(sum(g) in sW for g in M): return False
    for v in set(y):              # reduced: every entry of y is a class with >=2 elements in some realization
        if not any(len(C)>1 and sum(C)==v for r in R for C in r): return False
    return R
class Ivl:
    """the interval [W,y]: elements (multisets), rank, upper covers; atoms named by the merged pair"""
    def __init__(s,W,y):
        s.W=key(W);s.y=key(y)
        lv,up=interval(W,y);s.E=[Z for L in lv for Z in L];s.ix={Z:i for i,Z in enumerate(s.E)}
        s.rk={Z:r for r,L in enumerate(lv) for Z in L}
        s.G=[set(s.ix[u] for u in up.get(Z,())) for Z in s.E]
        s.sz=[len(L) for L in lv]
        s.vals=set(W)
    def sub(s,Z):
        """lower interval [0,Z] as a reduced sum-free pair (content, merged sums)"""
        W=list(s.W);ys=[]
        for v in Z:
            if v in s.vals: W.remove(v)
            else: ys.append(v)
        return key(W),key(ys)
    def atom_pair(s,Z):
        a=list(s.W)
        for v in Z:
            if v in s.vals and v in a: a.remove(v)
        assert len(a)==2,(Z,a);return key(a)
    def down(s,i):
        dn=[set() for _ in s.E]
        for a,S in enumerate(s.G):
            for b in S: dn[b].add(a)
        st=[i];seen={i}
        while st:
            u=st.pop()
            for v in dn[u]:
                if v not in seen: seen.add(v);st.append(v)
        return seen
