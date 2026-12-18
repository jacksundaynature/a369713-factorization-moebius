"""local gluings (Definition 1.2 of paper 6), from the definition."""
from collections import Counter
from itertools import permutations
from core import realizations, groups_M, vsum, key, contains


def fams_in(T, M):
    """all nonempty families (sorted tuples of groups) of members of M whose content is contained in T."""
    Ms = sorted(g for g in M if contains(T, g))
    out = set()

    def rec(i, rem, acc):
        if acc:
            out.add(tuple(sorted(acc)))
        for j in range(i, len(Ms)):
            g = Ms[j]
            if contains(rem, g):
                c = Counter(rem)
                c.subtract(Counter(g))
                rec(j, key(c.elements()), acc + [g])

    rec(0, key(T), [])
    return out


def data(W, y, zero):
    reals = realizations(W, y, zero)
    M = groups_M(reals)
    Rg = set(tuple(sorted(cl for cl in R if len(cl) >= 2)) for R in reals)
    F = {T: fams_in(T, M) for T in M}
    D = set([()])
    for R in Rg:
        parts = [[()] + sorted(fams_in(cl, M)) for cl in R]
        cur = {()}
        for p in parts:
            cur = {tuple(sorted(a + b)) for a in cur for b in p}
        D |= cur
    return reals, M, Rg, F, D


def cond_c(A, B, zero):
    CA = Counter(x for g in A for x in g)
    CB = Counter(x for g in B for x in g)
    lhs = Counter(vsum(g, zero) for g in A) + CB
    rhs = Counter(vsum(g, zero) for g in B) + CA
    return lhs == rhs


def local_gluings(d1, d2, zero1, zero2):
    _, M1, R1, F1, D1 = d1
    _, M2, R2, F2, D2 = d2
    if len(M1) != len(M2):
        return []
    L1 = sorted(M1)
    L2 = sorted(M2)
    D1l = sorted(D1)
    c1 = {(A, B): cond_c(A, B, zero1) for A in D1l for B in D1l}
    out = []
    for perm in permutations(L2):
        psi = dict(zip(L1, perm))
        if any(len(psi[g]) != len(g) for g in L1):
            continue
        ap = lambda fam: tuple(sorted(psi[g] for g in fam))
        # (a)
        if any({ap(f) for f in F1[T]} != F2[psi[T]] for T in L1):
            continue
        # (b)
        if {ap(R) for R in R1} != R2:
            continue
        # (c)
        if {ap(A) for A in D1} != D2:
            continue
        if all(c1[(A, B)] == cond_c(ap(A), ap(B), zero2) for A in D1l for B in D1l):
            out.append(psi)
    return out
