"""Independent check (shares no code with core.py).

Elements of V_lambda are generated directly as multisets of block vectors
(no merging); order is tested by an explicit refinement search (assign the
fine blocks to the coarse blocks so that the coarse blocks are the sums).

(1) LYM witnesses: for each (shape, x), recompute W_k, W_{k+1} and the upper
    covers of x, and check |up(x)| * W_k < W_{k+1}, i.e. the one-element set
    A={x} violates the normalized matching inequality |N(A)|/W_{k+1} >= |A|/W_k.
(2) Width by Dilworth on the full strict comparability graph (Kuhn matching)
    for small shapes, compared with max_k W_k.
"""
import itertools
import sys


def blocks_of(shape):
    """all nonzero vectors 0<=v<=shape"""
    return [v for v in itertools.product(*[range(a + 1) for a in shape]) if any(v)]


def partitions(shape):
    """all multiset partitions of shape, as sorted tuples of vectors"""
    B = sorted(blocks_of(shape))
    res = []

    def rec(rem, start, cur):
        if not any(rem):
            res.append(tuple(cur))
            return
        for i in range(start, len(B)):
            v = B[i]
            if all(x <= y for x, y in zip(v, rem)):
                cur.append(v)
                rec(tuple(y - x for x, y in zip(v, rem)), i, cur)
                cur.pop()

    rec(tuple(shape), 0, [])
    return res


def refines(fine, coarse):
    """True if fine <= coarse (fine blocks can be grouped into coarse blocks)."""
    if len(fine) < len(coarse):
        return False
    fine = sorted(fine, key=lambda v: -sum(v))
    caps = [list(c) for c in coarse]

    def rec(i):
        if i == len(fine):
            return all(not any(c) for c in caps)
        v = fine[i]
        tried = set()
        for c in caps:
            key = tuple(c)
            if key in tried:
                continue
            tried.add(key)
            if all(x <= y for x, y in zip(v, c)):
                for j in range(len(v)):
                    c[j] -= v[j]
                if rec(i + 1):
                    for j in range(len(v)):
                        c[j] += v[j]
                    return True
                for j in range(len(v)):
                    c[j] += v[j]
        return False

    return rec(0)


def rank(p, n):
    return n - len(p)


def check_witness(shape, x):
    n = sum(shape)
    P = partitions(shape)
    x = tuple(sorted(x))
    k = rank(x, n)
    Wk = sum(1 for p in P if rank(p, n) == k)
    Wk1 = sum(1 for p in P if rank(p, n) == k + 1)
    ups = [p for p in P if rank(p, n) == k + 1 and refines(x, p)]
    ok = len(ups) * Wk < Wk1
    print(f"shape {shape} x={x} rank {k}: W_k={Wk} W_k+1={Wk1} up(x)={len(ups)} "
          f"-> |up|*W_k={len(ups)*Wk} < W_k+1={Wk1}: {ok}")
    for u in ups:
        print("    cover:", u)
    return ok


def width(shape):
    n = sum(shape)
    P = partitions(shape)
    N = len(P)
    adj = [[j for j in range(N) if j != i and len(P[i]) > len(P[j]) and refines(P[i], P[j])]
           for i in range(N)]
    match = [-1] * N

    def aug(u, seen):
        for v in adj[u]:
            if not seen[v]:
                seen[v] = True
                if match[v] == -1 or aug(match[v], seen):
                    match[v] = u
                    return True
        return False

    M = sum(1 for u in range(N) if aug(u, [False] * N))
    W = {}
    for p in P:
        W[rank(p, n)] = W.get(rank(p, n), 0) + 1
    return N, N - M, max(W.values())


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    allok = True
    e = (1,)
    # Theorem 1 instances: x = (beta^m), lambda = m*beta
    allok &= check_witness([10], [(2,)] * 5)
    allok &= check_witness([12], [(2,)] * 6)
    allok &= check_witness([21], [(3,)] * 7)
    allok &= check_witness([24], [(3,)] * 8)
    # Theorem 2 instances: x = {all minority colours in one block} + singletons of colour 1
    allok &= check_witness([4, 2], [(0, 2)] + [(1, 0)] * 4)
    allok &= check_witness([4, 1, 1], [(0, 1, 1)] + [(1, 0, 0)] * 4)
    allok &= check_witness([7, 2], [(0, 2)] + [(1, 0)] * 7)
    allok &= check_witness([4, 1, 1, 1], [(0, 1, 1, 1)] + [(1, 0, 0, 0)] * 4)
    print("all witnesses OK:", allok)
    for sh in ([4, 2], [4, 1, 1], [10], [12], [5, 2], [3, 3], [1, 1, 1, 1, 1], [3, 2, 1], [6, 2], [1,1,1,1,1,1]):
        N, w, mw = width(sh)
        print(f"width check {sh}: |P|={N} width(Dilworth)={w} max W={mw} Sperner={w == mw}")
