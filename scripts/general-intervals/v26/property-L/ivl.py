"""Interval [W,y] from the definition (multisets between W and y, covers = merging two entries), D(W,y), q:D->[W,y].
Valid without sum-free. Interval part taken from an earlier program of the same author, without the Delta-mark code."""
import itertools
from collections import Counter,defaultdict
from pairs import T
def merges(Z):
    out=set()
    for i in range(len(Z)):
        for j in range(i): out.add(T(Z[:j]+Z[j+1:i]+Z[i+1:]+(Z[i]+Z[j],)))
    return out
class P:
    def __init__(s,W,y):
        W,y=T(W),T(y);s.W,s.y=W,y;lev=[{W}];up={}
        while len(next(iter(lev[-1])))>len(y):
            n=set()
            for Z in lev[-1]: up[Z]=merges(Z);n|=up[Z]
            lev.append(n)
        assert y in lev[-1]
        keep=[{y}]
        for L in reversed(lev[:-1]): keep.append({Z for Z in L if up[Z]&keep[-1]})
        s.lev=[sorted(k) for k in reversed(keep)];s.rk={Z:i for i,L in enumerate(s.lev) for Z in L}
        s.lc={Z:frozenset() for Z in s.rk}
        for i,L in enumerate(s.lev[:-1]):
            for Z in L:
                for V in up[Z]:
                    if V in s.rk: s.lc[V]|={Z}
        s.uc=defaultdict(set)
        for V in s.lc:
            for Z in s.lc[V]: s.uc[Z].add(V)
        s.n=len(s.rk);s.r=len(s.lev)-1
        s.at={Z:frozenset() for Z in s.rk}
        for L in s.lev[1:]:
            for Z in L:
                s.at[Z]=frozenset([Z]) if s.rk[Z]==1 else frozenset().union(*[s.at[V] for V in s.lc[Z]])
    def colors(s,rounds=4):
        c={Z:(s.rk[Z],len(s.lc[Z]),len(s.uc[Z])) for Z in s.rk}
        for _ in range(rounds): c={Z:hash((c[Z],T(c[V] for V in s.lc[Z]),T(c[V] for V in s.uc[Z]))) for Z in c}
        return c
def isos(A,B,cap=10**9):
    """all isomorphisms A->B (copied from ref325.isos): elements placed after their lower covers,
    candidates = elements of B with the same rank and the image lower-cover set."""
    if [len(l) for l in A.lev]!=[len(l) for l in B.lev]: return
    ca,cb=A.colors(),B.colors()
    if Counter(ca.values())!=Counter(cb.values()): return
    ix=defaultdict(list)
    for Z in B.rk: ix[(B.rk[Z],B.lc[Z])].append(Z)
    E=[Z for L in A.lev for Z in L]
    pos={a:i for i,a in enumerate(A.lev[1])};E.sort(key=lambda Z:(max([pos[a] for a in A.at[Z]],default=-1),A.rk[Z]))
    f={};used=set();cnt=[0]
    def rec(i):
        if cnt[0]>=cap: return
        if i==len(E): cnt[0]+=1;yield dict(f);return
        Z=E[i]
        for V in ix.get((A.rk[Z],frozenset(f[u] for u in A.lc[Z])),()):
            if V in used or ca[Z]!=cb[V]: continue
            f[Z]=V;used.add(V);yield from rec(i+1);used.discard(V);del f[Z]
    yield from rec(0)
def iso(A,B): return next(isos(A,B,1),None)
# ---- families ----
def parts2(c):
    """all multisets of disjoint sub-multisets (size>=2) of the tuple c  -> set of sorted tuples of groups"""
    out=set()
    def rec(rem,cur):
        out.add(T(cur))
        if len(rem)<2: return
        # choose next group containing the smallest remaining index or skip it
        a,rest=rem[0],rem[1:]
        rec(rest,cur)  # a unused
        for k in range(1,len(rest)+1):
            for ix in itertools.combinations(range(len(rest)),k):
                g=T((a,)+tuple(rest[i] for i in ix))
                rec(tuple(rest[i] for i in range(len(rest)) if i not in ix),cur+[g])
    rec(tuple(c),[]);return out
def nontriv(R): return T(c for c in R if len(c)>=2)
def families(Rs):
    """D = all families packing into some realization (as sorted tuples of groups)"""
    D=set()
    for R in Rs:
        per=[parts2(c) for c in R if len(c)>=2]
        for combo in itertools.product(*per):
            D.add(T(g for f in combo for g in f))
    return D
def bracket(W,z):
    c=Counter(W)
    for g in z: c-=Counter(g)
    return T(list(c.elements())+[sum(g) for g in z])
def rankf(z): return sum(len(g)-1 for g in z)
