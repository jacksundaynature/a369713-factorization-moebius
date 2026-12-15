"""Simple-colour law for P_lambda(t) := sum_{x in V_lambda} mu(0,x) t^{#blocks(x)} = t*chi_lambda(t).

  P_{(lambda,1)}(t) = t * sum_{0 <= b <= lambda} (-1)^{|b|} (|b|!/prod b_i!) P_{lambda-b}(t),  P_empty = 1.

Polynomials are lists c[j] = coefficient of t^j.
Functions:
  load(files)          -> dict shape -> P (from fast.py json lines, w_k -> P)
  closure(P, maxmass)  -> extend dict to every shape of mass <= maxmass using the law,
                          starting from simple-free shapes (plus empty).
"""
import json, sys
from math import factorial
from functools import lru_cache
from brute import partitions_int, subvecs


def w_to_P(w):
    n = len(w)
    P = [0] * (n + 1)
    for k, c in enumerate(w):
        P[n - k] = c
    return P


def P_to_w(P):
    n = len(P) - 1
    return [P[n - k] for k in range(n)]


def load(files):
    D = {(): [1]}
    for f in files:
        for line in open(f):
            r = json.loads(line)
            D[tuple(r["shape"])] = w_to_P(r["w"])
    return D


def shape(v):
    return tuple(sorted((a for a in v if a), reverse=True))


def multinom(b):
    r = factorial(sum(b))
    for a in b:
        r //= factorial(a)
    return r


def add(P, Q, c=1):
    if len(Q) > len(P):
        P = P + [0] * (len(Q) - len(P))
    for i, q in enumerate(Q):
        P[i] += c * q
    return P


def law_step(lam, D):
    """P_{(lam,1)} from the P_{lam-b}."""
    acc = [0]
    for b in subvecs(lam):
        s = sum(b)
        c = (-1) ** s * multinom(b)
        acc = add(acc, D[shape(tuple(l - x for l, x in zip(lam, b)))], c)
    return [0] + acc  # multiply by t


def closure(D, maxmass):
    for n in range(1, maxmass + 1):
        for lam in sorted(partitions_int(n), key=lambda l: l.count(1)):
            if 1 in lam and lam not in D:
                base = list(lam)
                base.remove(1)
                D[lam] = law_step(tuple(base), D)
    return D


if __name__ == "__main__":
    # self-check: compare law predictions with directly computed shapes
    D = load(sys.argv[1:])
    direct = {k: v for k, v in D.items() if k and 1 in k}
    sf = {k: v for k, v in D.items() if not (k and 1 in k)}
    maxm = max(sum(k) for k in D)
    E = closure(dict(sf), maxm)
    bad = 0
    for k, v in direct.items():
        if E.get(k) != v:
            bad += 1
            print("MISMATCH", k, v, E.get(k))
    print("compared", len(direct), "shapes with a simple colour; mismatches", bad)
