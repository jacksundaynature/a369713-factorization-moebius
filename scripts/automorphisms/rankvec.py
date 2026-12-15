"""Rank vectors of V_lambda via the generating function
prod_{0 != v <= lam} 1/(1 - y x^v)  (multiset partitions counted by #blocks).
Checks whether rank vectors separate all shapes of the same mass."""
import sys
from itertools import product
from vposet import partitions_of


def rank_vector(lam):
    d = len(lam)
    N = sum(lam)
    vecs = [v for v in product(*[range(l + 1) for l in lam]) if any(v)]
    # table: dict vector -> list coeffs by #blocks
    zero = (0,) * d
    T = {zero: [1] + [0] * N}
    allv = list(product(*[range(l + 1) for l in lam]))
    for v in vecs:  # multiply by 1/(1 - y x^v): T[w] += y*T[w-v] in increasing order
        for w in allv:  # product order is lexicographic, w-v comes before w
            u = tuple(a - b for a, b in zip(w, v))
            if min(u) < 0:
                continue
            src = T.get(u)
            if src is None:
                continue
            dst = T.setdefault(w, [0] * (N + 1))
            for k in range(N):
                if src[k]:
                    dst[k + 1] += src[k]
    blocks = T[tuple(lam)]
    # rank = N - #blocks
    return tuple(blocks[N - r] for r in range(N))


if __name__ == "__main__":
    M = int(sys.argv[1])
    for n in range(1, M + 1):
        seen = {}
        shapes = list(partitions_of(n))
        for lam in shapes:
            seen.setdefault(rank_vector(lam), []).append(lam)
        coll = [v for v in seen.values() if len(v) > 1]
        print(n, len(shapes), "collisions:", coll, flush=True)
