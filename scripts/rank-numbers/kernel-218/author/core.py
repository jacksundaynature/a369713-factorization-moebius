"""Core utilities: rank rows W_k(alpha) for small vectors, kernel K_beta(k,r)."""
from functools import lru_cache
from itertools import product
from math import comb

def sub_vectors(beta):
    return list(product(*[range(b+1) for b in beta]))

@lru_cache(maxsize=None)
def rank_row(alpha):
    """W_k(alpha) for k=0..|alpha| as tuple; alpha a sorted tuple (zeros removed)."""
    alpha = tuple(sorted((a for a in alpha if a > 0), reverse=True))
    n = sum(alpha)
    if n == 0:
        return (1,)
    # enumerate vector partitions via generating function: product over nonzero v<=alpha of 1/(1-t x^v)
    vecs = [v for v in product(*[range(a+1) for a in alpha]) if any(v)]
    # dp over vectors: dict (vector) -> poly in t (list)
    dims = [a+1 for a in alpha]
    import numpy as np
    shape = tuple(dims) + (n+1,)
    dp = np.zeros(shape, dtype=object)
    dp[(0,)*len(alpha)+(0,)] = 1
    for v in vecs:
        # multiply by 1/(1 - t x^v): dp[w] += t*dp[w-v] iterating w in increasing order
        for w in product(*[range(a+1) for a in alpha]):
            if all(w[i] >= v[i] for i in range(len(alpha))):
                prev = tuple(w[i]-v[i] for i in range(len(alpha)))
                dp[w][1:] = dp[w][1:] + dp[prev][:-1]
    return tuple(int(c) for c in dp[tuple(alpha)])

def W(alpha, k):
    row = rank_row(tuple(sorted((a for a in alpha if a > 0), reverse=True)))
    return row[k] if 0 <= k < len(row) else 0

def kernel_poly_coeffs(beta):
    """Return dict i -> function r -> K_beta(r+i, r) (exact int), i in 0..|beta|."""
    subs = sub_vectors(beta)
    def K(k, r):
        if r < 1:
            return 0
        i = k - r
        if i < 0 or i > sum(beta):
            return 0
        tot = 0
        for a in subs:
            w = W(a, i)
            if w == 0:
                continue
            p = 1
            for bj, aj in zip(beta, a):
                d = bj - aj
                p *= comb(d + r - 1, d)
            tot += w * p
        return tot
    return K

if __name__ == "__main__":
    print(rank_row((4,)), rank_row((4,4)), rank_row((2,1,1)))
    K = kernel_poly_coeffs((2,))
    print([[K(k, r) for r in range(1, 6)] for k in range(1, 8)])
