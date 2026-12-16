"""Local rules of ANS-259 as moves on canonical forms (combinatorial, no posets).
R2, R3 (one block, colour swap, possibly with a fresh colour), I3 is NOT implemented here (needs all blocks deg<=3);
closure(x) = BFS over canonical forms reachable by R2/R3 moves (both directions: R2 inverse = merge)."""
import sys
sys.path.insert(0, '../REQ-257')
from q23help import canon_blocks
from itertools import product
def le(a, b): return all(p <= q for p, q in zip(a, b))
def submonos(T): return {m for m in product(*[range(e + 1) for e in T]) if sum(m) >= 2}
def norm(bl):
    bl = [tuple(b) for b in bl if sum(b) >= 2]; d = max(len(b) for b in bl)
    return [b + (0,) * (d - len(b)) for b in bl]
def canon(bl): return canon_blocks(norm(bl))
def r3_moves(bl):
    bl = [b + (0,) for b in norm(bl)]; d = len(bl[0]); out = set()
    for t, T in enumerate(bl):
        R = bl[:t] + bl[t + 1:]
        sh = {m for m in submonos(T) if any(le(m, C) for C in R)}
        for u in range(d):
            for v in range(u + 1, d):
                if T[u] == T[v]: continue
                sw = lambda m: tuple(m[v] if c == u else m[u] if c == v else m[c] for c in range(d))
                S2 = sw(T)
                sh2 = {m for m in submonos(S2) if any(le(m, C) for C in R)}
                if sh2 == sh and all(sw(m) == m for m in sh):
                    out.add(canon(R + [S2]))
    return out
def r2_moves(bl):
    bl = norm(bl); d = len(bl[0]); out = set()
    for t, T in enumerate(bl):                       # split
        R = bl[:t] + bl[t + 1:]
        for u in range(d):
            if T[u] not in (3, 4): continue
            oth = [c for c in range(d) if c != u and T[c]]
            if not (len(oth) == 0 or (len(oth) == 1 and T[oth[0]] == 1)): continue
            if any(C[u] >= 2 for C in R): continue
            out.add(canon(R + [tuple(2 * (c == u) for c in range(d)), tuple(T[c] - (c == u) for c in range(d))]))
    for i, A in enumerate(bl):                       # merge (inverse of split)
        if sorted(A) != sorted([2] + [0] * (d - 1)): continue
        u = A.index(2)
        for j, T in enumerate(bl):
            if j == i or T[u] not in (2, 3): continue
            oth = [c for c in range(d) if c != u and T[c]]
            if not (len(oth) == 0 or (len(oth) == 1 and T[oth[0]] == 1)): continue
            Tn = tuple(T[c] + (c == u) for c in range(d))
            R = [b for k, b in enumerate(bl) if k not in (i, j)]
            if any(C[u] >= 2 for C in R): continue
            out.add(canon(R + [Tn]))
    return out
def closure(bl, limit=20000):
    start = canon(bl); seen = {start}; st = [start]
    while st and len(seen) < limit:
        x = st.pop()
        for y in r3_moves(list(x)) | r2_moves(list(x)):
            if y not in seen: seen.add(y); st.append(y)
    return seen
