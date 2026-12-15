"""Enumerate ALL residual coatoms {alpha,beta} (|alpha|,|beta|>=2) not covered by
Theorem D's hypothesis:  alpha != beta with s(alpha), s(beta) <= 6, or alpha == beta with s(alpha) <= 4.
For each, compute maxD over coatoms of I = [0,{alpha,beta}] exactly (dinv.D_I).
Output the cases with maxD <= 3 (these need another argument)."""
from itertools import permutations, product
from math import prod
from dinv import D_I


def s(v):
    P = prod(x + 1 for x in v)
    even = all(x % 2 == 0 for x in v)
    return (P - 2 + (1 if even else 0)) // 2


def small_shapes(bound):
    """shapes (sorted desc, positive) with s <= bound and mass >= 2"""
    out = []
    def rec(prefix, mx):
        if prefix and sum(prefix) >= 2 and s(prefix) <= bound:
            out.append(tuple(prefix))
        if len(prefix) >= 4:
            return
        for x in range(1, mx + 1):
            q = prefix + [x]
            if prod(y + 1 for y in q) > 2 * bound + 3:
                break
            rec(q, x)
    rec([], 30)
    return out


def canon(lam_vec, a, b):
    """canonical form of (lambda, {alpha,beta}) up to colour permutation; drop zero colours"""
    d = len(lam_vec)
    best = None
    for p in permutations(range(d)):
        L = tuple(lam_vec[i] for i in p)
        A = tuple(a[i] for i in p)
        B = tuple(b[i] for i in p)
        key = (L, tuple(sorted((A, B))))
        if best is None or key > best:
            best = key
    return best


def pairs(bound_ne, bound_eq):
    seen = set()
    S = small_shapes(bound_ne)
    for al in S:
        for be in S:
            ka, kb = len(al), len(be)
            # beta colour j maps to alpha colour m[j] or new (None), injective
            for m in product(*[list(range(ka)) + [None] for _ in range(kb)]):
                used = [x for x in m if x is not None]
                if len(used) != len(set(used)):
                    continue
                d = ka + sum(1 for x in m if x is None)
                A = list(al) + [0] * (d - ka)
                B = [0] * d
                nxt = ka
                for j, x in enumerate(m):
                    if x is None:
                        B[nxt] = be[j]
                        nxt += 1
                    else:
                        B[x] = be[j]
                A, B = tuple(A), tuple(B)
                if A == B and s(al) > bound_eq:
                    continue
                L = tuple(x + y for x, y in zip(A, B))
                c = canon(L, A, B)
                if c in seen:
                    continue
                seen.add(c)
                yield c


if __name__ == "__main__":
    print("small shapes (s<=6):", small_shapes(6))
    tot = 0
    bad = []
    for L, (A, B) in pairs(6, 4):
        tot += 1
        if len([x for x in L if x]) < 2:
            continue  # one colour handled by ANS-245
        m = max(D_I(A, B).values())
        if m <= 3:
            bad.append((sum(L), L, A, B, m))
    bad.sort()
    print("residual pairs:", tot, " with maxD<=3 (d>=2):", len(bad))
    for x in bad:
        print("  N=%d lam=%s alpha=%s beta=%s maxD=%d" % x)
