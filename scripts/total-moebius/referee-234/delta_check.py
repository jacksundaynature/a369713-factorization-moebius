#!/usr/bin/env python3
"""Independent check of ANS-235 L1, L3 and the P1' type table for (3,2^m), m<=4,
using the definition-based mu of mob.py (no core recurrence)."""
import sys, itertools
from fractions import Fraction
from collections import defaultdict
from mob import vp, downset
from Echeck import E_B


def mu_all(lam):
    elems = sorted(vp(lam), key=lambda e: -len(e))
    mu = {}
    for s in elems:
        if len(s) == sum(lam):
            mu[s] = 1
            continue
        mu[s] = -sum(mu[p] for p in downset(s) if p != s)
    return mu


def cfun(e, k):
    r = Fraction(1)
    for j in range(k):
        r = r * (e + j) / (j + 1)
    return r


def Eshape(v):
    return E_B(tuple(sorted((x for x in v if x), reverse=True)))


def is_core_block(v):
    return sum(v) >= 3 and sum(1 for x in v if x) >= 2


def wE(P):
    cnt = defaultdict(int)
    for v in P:
        cnt[v] += 1
    r = Fraction(1)
    for v, k in cnt.items():
        r *= cfun(Eshape(v), k)
    return r


def connected(P):
    n = len(P)
    sup = [frozenset(i for i, x in enumerate(v) if x) for v in P]
    seen = {0}
    st = [0]
    while st:
        i = st.pop()
        for j in range(n):
            if j not in seen and sup[i] & sup[j]:
                seen.add(j); st.append(j)
    return len(seen) == n


def run(lam):
    mu = mu_all(lam)
    top = (tuple(lam),)
    D = mu[top] - E_B(tuple(sorted(lam, reverse=True)))
    tot = Fraction(0); totc = Fraction(0)
    types = []
    for P, m in mu.items():
        if not all(is_core_block(v) for v in P):
            continue
        d = m - wE(P)
        tot += d
        if connected(P):
            totc += d
        if len(P) >= 2 and d != 0:
            types.append((P, d, connected(P)))
    return D, tot, totc, types


if __name__ == "__main__":
    for m in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 5):
        lam = (3,) + (2,) * m
        D, tot, totc, types = run(lam)
        print(f"m={m} D={D} sum_all_delta={tot} sum_connected_delta={totc}")
        disc = [t for t in types if not t[2]]
        conn = [t for t in types if t[2]]
        print(f"  nonzero delta, |C|>=2: connected {len(conn)}, disconnected {len(disc)}; "
              f"-sum_connected(|C|>=2) = {-sum(t[1] for t in conn)}")
        byshape = defaultdict(list)
        for P, d, c in conn:
            # type: number of blocks and a-content of each block
            key = (len(P), tuple(sorted(v[0] for v in P)))
            byshape[key].append(d)
        for k, ds in sorted(byshape.items()):
            print("   ", k, "count", len(ds), "values", sorted(set(ds)), "sum", sum(ds))
