"""Independent implementation of the core recurrence (ANS-120 (19)-(20)):
w(P) = - sum_{Q core, Q < P} c(P,Q) w(Q),  c(P,Q) = sum_{S subset A} (-1)^{|S|} [Q+S packs into P],
A = {(2,0),(1,1),(0,2)}.  Packing by brute force (DFS over bins)."""
from functools import lru_cache
from itertools import combinations
import sys

A = [(2, 0), (1, 1), (0, 2)]

def canon(blocks):
    return tuple(sorted(blocks, reverse=True))

@lru_cache(maxsize=None)
def packs(Q, P):
    """Q, P canonical tuples. Can blocks of Q be assigned to bins of P (coordinatewise sums <= capacity)?"""
    if not Q:
        return True
    q = Q[0]
    rest = Q[1:]
    tried = set()
    Pl = list(P)
    for i, p in enumerate(Pl):
        if p in tried:
            continue
        tried.add(p)
        if q[0] <= p[0] and q[1] <= p[1]:
            r = (p[0] - q[0], p[1] - q[1])
            newP = canon(Pl[:i] + [r] + Pl[i + 1:])
            if packs(rest, newP):
                return True
    return False

def is_core_block(v):
    return v[0] >= 1 and v[1] >= 1 and v[0] + v[1] >= 3

def core_blocks_upto(a, b):
    return sorted([(i, j) for i in range(1, a + 1) for j in range(1, b + 1) if i + j >= 3], reverse=True)

def cores_below(P):
    """all core multisets Q (canonical) that pack into P (including empty and P)."""
    sa = sum(v[0] for v in P); sb = sum(v[1] for v in P)
    blocks = core_blocks_upto(sa, sb)
    out = []
    def rec(start, cur, ra, rb):
        Q = tuple(cur)
        if packs(Q, P):
            out.append(Q)
        else:
            return  # adding blocks cannot make it pack
        for k in range(start, len(blocks)):
            v = blocks[k]
            if v[0] <= ra and v[1] <= rb:
                cur.append(v)
                rec(k, cur, ra - v[0], rb - v[1])
                cur.pop()
    rec(0, [], sa, sb)
    return out

def cPQ(P, Q):
    s = 0
    for r in range(4):
        for S in combinations(A, r):
            if packs(canon(list(Q) + list(S)), P):
                s += (-1) ** r
    return s

W = {(): 1}
def w(P):
    P = canon(P)
    if P in W:
        return W[P]
    tot = 0
    for Q in cores_below(P):
        if Q == P:
            continue
        c = cPQ(P, Q)
        if c:
            tot += c * w(Q)
    W[P] = -tot
    return W[P]

if __name__ == "__main__":
    for k in range(2, int(sys.argv[1]) + 1):
        print(k, w(((k, k),)), flush=True)
