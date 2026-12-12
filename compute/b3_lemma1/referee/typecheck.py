"""Referee check of ANS-154 §4.3 with MY prover (myprover.py), over ALL subsets D of W(t) (not only the (t,D) pairs
reached from (t, empty)).
 (1) Phi-consistency: for A0 <= a <= A1, status(t,D) in {None, 0, positive} depends only on
     (kappa3(t), pattern(D)), pattern = set of minimal deficit vectors of the elements of D.
 (2) Local-structure check (supports the by-hand type lemma): for all t of size A0..A1 with equal kappa4(t)
     (caps 4), the deficit-vector images of W(t), of the strict order on W(t), of the tie-break order, and, for every
     candidate cone element c and every D, of (kappa3(c), pattern of D_c relative to c) coincide.
usage: python3 typecheck.py A0 A1"""
import sys
from itertools import combinations
import myprover as M

A0, A1 = int(sys.argv[1]), int(sys.argv[2])
def kap(t, K):
    p, q, r = t; return (min(p, K), min(q - p, K), min(r - q, K))
def pat(t, D):
    Wt = M.Wset(t); return frozenset(Wt[x] for x in D)

phi = {}; bad = 0; n = 0; nonefail_empty = []
for a in range(A0, A1 + 1):
    for t in M.triples(a):
        Wt = M.Wset(t); els = sorted(Wt, key=lambda x: Wt[x])
        for k in range(len(els) + 1):
            for D in combinations(els, k):
                D = frozenset(D)
                v = M.status(t, D); n += 1
                cls = None if v is None else (v > 0)
                key = (kap(t, 3), pat(t, D))
                if key in phi and phi[key] != cls:
                    bad += 1
                    if bad <= 10: print("INCONSISTENT", t, sorted(pat(t, D)), cls, phi[key])
                phi.setdefault(key, cls)
                if not D and v is None: nonefail_empty.append(t)
print(f"(1) all-D consistency for {A0}<=a<={A1}: {n} pairs, {len(phi)} classes, inconsistencies {bad}; "
      f"failures at D=empty: {len(nonefail_empty)}", flush=True)

# (2) local structure signature, keyed by kappa4
def sig(t):
    Wt = M.Wset(t)
    ds = {x: Wt[x] for x in Wt}
    Wd = frozenset(ds.values())
    order = frozenset((ds[x], ds[y]) for x in Wt for y in Wt if M.less(x, y))
    tie = tuple(sorted(ds.values()))  # the order key is the deficit itself
    kids = []
    for c in Wt:
        below = frozenset(ds[x] for x in Wt if M.less(x, c))
        # map each W(t) element below c to its minimal deficit relative to c
        Wc = M.Wset(c) if max(c) >= 2 else {}
        rel = frozenset((ds[x], Wc.get(x)) for x in Wt if M.less(x, c))
        kids.append((ds[c], kap(c, 3), sum(t) - sum(c), rel))
    return (Wd, order, tie, frozenset(kids))
S = {}; bad2 = 0; m = 0
for a in range(A0, A1 + 1):
    for t in M.triples(a):
        k = kap(t, 4); s = sig(t); m += 1
        if k in S and S[k][1] != s:
            bad2 += 1
            if bad2 <= 10: print("SIGNATURE DIFFERS", t, S[k][0])
        S.setdefault(k, (t, s))
print(f"(2) local-structure signatures for {A0}<=a<={A1}: {m} triples, {len(S)} kappa4 classes, differences {bad2}")
