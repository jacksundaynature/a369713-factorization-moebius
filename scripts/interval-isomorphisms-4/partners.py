"""Exhaustive partner search organised by atoms: every element t' of the nonunit model with the same rank r and the
same number a of atoms (distinct degree-2 monomials dividing a monomial of t') as t.
t' is determined by its atom set A (a degree-2 monomials; every colour of t' occurs in A, so <= 2a colours) and a
multiset of monomials all of whose degree-2 divisors lie in A, with total rank r, and whose degree-2 divisors are
exactly A.  Atom sets are enumerated up to colour permutation (canonical form), so the search is complete up to
renaming colours."""
import sys
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from itertools import product, combinations
from q23help import canon_blocks
def deg2_divisors(m):
    d = len(m); out = set()
    for i in range(d):
        for j in range(i, d):
            v = [0] * d; v[i] += 1; v[j] += 1
            if all(v[k] <= m[k] for k in range(d)): out.add(tuple(v))
    return out
def atom_sets(a):
    """graphs with loops (a distinct edges) up to isomorphism, every vertex covered; colours introduced in order"""
    seen = set(); out = []
    def rec(edges, k):
        if len(edges) == a:
            C = k; A = []
            for (i, j) in edges:
                v = [0] * C; v[i] += 1; v[j] += 1; A.append(tuple(v))
            key = canon_blocks(A)
            if key not in seen: seen.add(key); out.append([tuple(m) for m in key])
            return
        for i in range(k + 1):
            for j in range(i, min(k + 2, 2 * a) ):
                ni = k + (i == k) ; nk = max(k, i + 1, j + 1)
                if j > k + 1 or (i == k and j > k + 1): continue
                if i == k and j == k + 1: nk = k + 2
                e = (i, j)
                if e in edges: continue
                if nk - k > 2: continue
                rec(edges + [e], nk)
    rec([], 0)
    return out
def partners(r, a):
    res = set()
    for A in atom_sets(a):
        C = len(A[0]); Aset = set(A)
        allowed = [m for m in product(range(r + 2), repeat=C) if 2 <= sum(m) <= r + 1 and deg2_divisors(m) <= Aset]
        allowed.sort(key=lambda m: (sum(m), m))
        def rec(start, left, cur, cov):
            if left == 0:
                if cov == Aset: res.add(canon_blocks(list(cur)))
                return
            for i in range(start, len(allowed)):
                dd = sum(allowed[i]) - 1
                if dd <= left: rec(i, left - dd, cur + [allowed[i]], cov | deg2_divisors(allowed[i]))
        rec(0, r, [], set())
    return res
