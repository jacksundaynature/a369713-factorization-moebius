"""Independent referee code for ANS-218 (does not import the author's code).

- brute_row(shape): W_k by explicit enumeration of set partitions of a word and
  deduplication into multisets of multisets (definition-level check).
- dp_rows(beta): W_k(alpha) for every alpha <= beta via the product
  prod_{0 != v <= beta} 1/(1 - t x^v), own implementation.
- kernel(beta): K_beta(k, r) from the ANS-201 formula, own implementation.
"""
from itertools import product
from math import comb, factorial
from functools import lru_cache


def set_partitions(n):
    """restricted growth strings of length n"""
    a = [0] * n
    def rec(i, m):
        if i == n:
            yield a
            return
        for c in range(m + 1):
            a[i] = c
            yield from rec(i + 1, max(m, c + 1) if c == m else m)
    if n == 0:
        yield []
        return
    a[0] = 0
    yield from rec(1, 1)


def brute_row(shape):
    word = []
    for col, m in enumerate(shape):
        word += [col] * m
    n = len(word)
    seen = set()
    for rgs in set_partitions(n):
        blocks = {}
        for pos, b in enumerate(rgs):
            blocks.setdefault(b, []).append(word[pos])
        canon = tuple(sorted(tuple(sorted(bl)) for bl in blocks.values()))
        seen.add(canon)
    row = [0] * (n + 1)
    for c in seen:
        row[len(c)] += 1
    if n == 0:
        row = [1]
    return row


def dp_rows(beta):
    """dict alpha(tuple, same coordinates as beta) -> list W_0..W_b"""
    beta = tuple(beta)
    b = sum(beta)
    cells = list(product(*[range(x + 1) for x in beta]))  # lex order
    dp = {w: [0] * (b + 1) for w in cells}
    dp[tuple([0] * len(beta))][0] = 1
    for v in cells:
        if not any(v):
            continue
        for w in cells:  # lex increasing => w - v processed before w
            if all(w[i] >= v[i] for i in range(len(beta))):
                p = tuple(w[i] - v[i] for i in range(len(beta)))
                src, dst = dp[p], dp[w]
                for t in range(b):
                    if src[t]:
                        dst[t + 1] += src[t]
    return dp


def kernel(beta):
    beta = tuple(beta)
    b = sum(beta)
    rows = dp_rows(beta)
    cells = list(rows)
    @lru_cache(maxsize=None)
    def K(k, r):
        if r < 1:
            return 0
        i = k - r
        if i < 0 or i > b:
            return 0
        tot = 0
        for a in cells:
            w = rows[a][i]
            if w:
                p = 1
                for bj, aj in zip(beta, a):
                    p *= comb(bj - aj + r - 1, bj - aj)
                tot += w * p
        return tot
    return K, rows


@lru_cache(maxsize=None)
def stirling2(n, k):
    if n == k:
        return 1
    if k == 0 or k > n:
        return 0
    return k * stirling2(n - 1, k) + stirling2(n - 1, k - 1)


def row_via_kernel(beta, j):
    K, _ = kernel(beta)
    b = sum(beta)
    return [sum(stirling2(j, r) * K(k, r) for r in range(1, j + 1)) for k in range(b + j + 1)]


def lc_fail(row):
    return [k for k in range(1, len(row) - 1) if row[k] ** 2 < row[k - 1] * row[k + 1]]


def unimodal(row):
    i = 0
    n = len(row)
    while i + 1 < n and row[i + 1] >= row[i]:
        i += 1
    while i + 1 < n and row[i + 1] <= row[i]:
        i += 1
    return i == n - 1


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest
