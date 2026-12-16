# Numerical checks of the lemmas of ANS-255 (all shapes with >= 2 primes, mass <= MAX)
import sys
from explore1 import partitions, kind
from poset import *
from univ import universal

def tau(v):
    r = 1
    for x in v: r *= x + 1
    return r
def coat_formula(v): return (tau(v) - 1) // 2
def L_formula(lam, i, k):
    e = lam[i]; T = tau([x for j, x in enumerate(lam) if j != i])
    return k // 2 + ((e - k + 1) * T - 1) // 2
def cpk(lam, i, k):
    a = tuple(k if j == i else 0 for j in range(len(lam)))
    return norm((a, sub(lam, a)))
def reps(c, lam):
    """all (i,k) with c = {p_i^k, n/p_i^k}"""
    out = []
    for b in c:
        nz = [j for j, x in enumerate(b) if x]
        if len(nz) == 1: out.append((nz[0], b[nz[0]]))
    return out

MAX = int(sys.argv[1])
fails = Counter()
for Om in range(2, MAX + 1):
    for lam in partitions(Om):
        r = len(lam)
        if r == 1: continue
        cs = coatoms(lam)
        lc = {c: lowercovers(c) for c in cs}
        U = [c for c in cs if universal(c, lam)]
        # brute-force universality (adjacency via common lower covers) agrees with divisor criterion
        for c in cs:
            ub = all(d == c or (lc[c] & lc[d]) for d in cs)
            if ub != (c in U): fails['univ-criterion'] += 1
        # L formula
        for c in cs:
            a, b = c
            if a != b and len(lc[c]) != coat_formula(a) + coat_formula(b): fails['L-formula'] += 1
        # A1: every universal coatom is {p^k, n/p^k}, 1<=k<=max(1,e_p-1)
        for c in U:
            if not any(1 <= k <= max(1, lam[i] - 1) for i, k in reps(c, lam)): fails['A1'] += 1; print('A1', lam, c)
        # lemma c: universal c, c' with >=2 common lower covers have a common prime in representations
        for c in U:
            for d in U:
                if c < d and len(lc[c] & lc[d]) >= 2:
                    if not ({i for i, k in reps(c, lam)} & {i for i, k in reps(d, lam)}): fails['lemma-c'] += 1; print('c', lam, c, d)
        # c_{p,1} and c_{p,k} (2<=k<=e-1) have >= 2 common lower covers
        for i in range(r):
            for k in range(2, lam[i]):
                if len(lc[cpk(lam, i, 1)] & lc[cpk(lam, i, k)]) < 2: fails['DA-pk'] += 1
        # L inequality and its exceptions
        for i in range(r):
            e = lam[i]; R = [x for j, x in enumerate(lam) if j != i]; T = tau(R)
            L1 = len(lc[cpk(lam, i, 1)])
            for k in range(2, e):
                Lk = len(lc[cpk(lam, i, k)])
                if Lk != L_formula(lam, i, k): fails['Lpk-formula'] += 1
                if L1 < Lk: fails['L-ineq'] += 1
                exc = (k == 2) and (T == 2 or (T == 3 and e % 2 == 0))
                if (L1 == Lk) != exc:
                    if not (L1 == Lk and exc is False):
                        pass
                    fails['L-exc-mismatch' if L1 == Lk else 'L-exc-not-tight'] += 1
                    print('Lexc', lam, i, k, L1, Lk, exc)
print('MAX', MAX, 'fails', dict(fails))
