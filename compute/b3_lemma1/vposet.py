# The poset V_{a,b} of partitions of the multiset {r^a, s^b}: elements are multisets (sorted tuples) of nonzero
# vectors (red, blue); order = merging blocks.  Verbatim excerpts of two earlier helper modules (norm, le; vparts),
# collected here so that model3.py and s2.py run on their own.
import sys
sys.setrecursionlimit(10000)
def norm(z): return tuple(sorted(z,reverse=True))
def le(z,y):
    """z <= y: the blocks of z can be grouped so that the groups sum to the blocks of y."""
    z=list(z); y=list(y); dim=len(y[0])
    rem=[list(b) for b in y]
    z.sort(reverse=True)
    def rec(k):
        if k==len(z): return all(all(c==0 for c in r) for r in rem)
        seen=set()
        for r in rem:
            t=tuple(r)
            if t in seen: continue
            seen.add(t)
            if all(r[c]>=z[k][c] for c in range(dim)):
                for c in range(dim): r[c]-=z[k][c]
                ok=rec(k+1)
                for c in range(dim): r[c]+=z[k][c]
                if ok: return True
        return False
    return rec(0)
def vparts(a,b,maxv=None):
    # multisets of nonzero vectors summing to (a,b), nonincreasing order
    if a==0 and b==0:
        yield (); return
    for i in range(a,-1,-1):
        for j in range(b,-1,-1):
            if i==0 and j==0: continue
            v=(i,j)
            if maxv is not None and v>maxv: continue
            for rest in vparts(a-i,b-j,v):
                yield (v,)+rest

