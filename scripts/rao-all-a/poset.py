"""Brute-force models of the multiset-partition poset V_{a,3} and its support subposet S_{a,3}.
Blocks are (red, blue). Elements of V: sorted tuples of blocks.  Order: refinement (merging).
"""
import itertools, functools, sys
from collections import defaultdict

def multiset_partitions(a, b):
    """all multisets of blocks (r,c), r+c>=1, sum r = a, sum c = b; returned as sorted tuples"""
    blocks = [(r, c) for r in range(a+1) for c in range(b+1) if r+c >= 1]
    blocks.sort()
    res = []
    def rec(i, ra, rb, cur):
        if ra == 0 and rb == 0:
            res.append(tuple(cur)); return
        for j in range(i, len(blocks)):
            r, c = blocks[j]
            if r <= ra and c <= rb:
                cur.append((r, c)); rec(j, ra-r, rb-c, cur); cur.pop()
    rec(0, a, b, [])
    return res

def leq_V(x, y):
    """x <= y iff blocks of x can be grouped so that groups sum to blocks of y"""
    y = list(y)
    x = sorted(x, reverse=True)
    @functools.lru_cache(None)
    def rec(i, rem):
        if i == len(x):
            return all(r == (0, 0) for r in rem)
        seen = set()
        for j, (r, c) in enumerate(rem):
            if (r, c) in seen: continue
            seen.add((r, c))
            xr, xc = x[i]
            if xr <= r and xc <= c:
                new = list(rem); new[j] = (r-xr, c-xc)
                if rec(i+1, tuple(sorted(new))):
                    return True
        return False
    return rec(0, tuple(sorted(y)))

def in_S(x):
    cnt = defaultdict(int)
    for blk in x: cnt[blk] += 1
    for (r, c), m in cnt.items():
        if (r == 0 or c == 0) and r + c >= 3: return False
    for z in [(2, 0), (1, 1), (0, 2)]:
        if cnt[z] > 1: return False
    return True

def rank(x, a, b):
    return a + b - len(x)

class Poset:
    def __init__(self, elems, leq):
        self.E = list(elems)
        self.idx = {e: i for i, e in enumerate(self.E)}
        n = len(self.E)
        self.up = [set() for _ in range(n)]   # strictly greater
        for i in range(n):
            for j in range(n):
                if i != j and leq(self.E[i], self.E[j]):
                    self.up[i].add(j)
        self.down = [set() for _ in range(n)]
        for i in range(n):
            for j in self.up[i]: self.down[j].add(i)

def V_poset(a, b, support=False):
    E = multiset_partitions(a, b)
    if support: E = [x for x in E if in_S(x)]
    return Poset(E, leq_V)
