# O(lambda) = number of S_lambda-orbits of maximal chains of Pi_n. Independent (referee).
import sys, itertools, json
from math import factorial
from functools import lru_cache
from collections import Counter
sys.setrecursionlimit(10000)

def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n-p, p):
            yield (p,) + rest

def M(n):
    r = 1
    for l in range(2, n+1): r *= l*(l-1)//2
    return r

def fixed_chains(perm):
    n = len(perm)
    def img(B): return frozenset(perm[i] for i in B)
    memo = {}
    def F(pi):
        if len(pi) == 1: return 1
        if pi in memo: return memo[pi]
        bl = list(pi); s = 0
        for i in range(len(bl)):
            for j in range(i+1, len(bl)):
                U = bl[i] | bl[j]
                # invariant iff {Bi,Bj} is g-stable
                a, b = img(bl[i]), img(bl[j])
                if {a, b} == {bl[i], bl[j]}:
                    s += F(frozenset(pi - {bl[i], bl[j]}) | {U})
        memo[pi] = s
        return s
    return F(frozenset(frozenset([i]) for i in range(n)))

def cycle_types(a):
    # Counter: cycle type (sorted tuple) -> number of elements in S_a
    out = Counter()
    for mu in partitions(a):
        z = 1
        for k, m in Counter(mu).items(): z *= k**m * factorial(m)
        out[mu] = factorial(a)//z
    return out

def rep_perm(ct):
    perm = []; base = 0
    for c in ct:
        cyc = list(range(base, base+c))
        perm += cyc[1:] + cyc[:1]
        base += c
    return tuple(perm)

_fix = {}
def fix_ct(ct):
    if ct not in _fix:
        _fix[ct] = fixed_chains(rep_perm(ct))
    return _fix[ct]

def O_burnside(lam):
    dist = Counter({(): 1})
    for a in lam:
        nd = Counter()
        for t, c in dist.items():
            for mu, d in cycle_types(a).items():
                nd[tuple(sorted(t + mu, reverse=True))] += c*d
        dist = nd
    order = 1
    for a in lam: order *= factorial(a)
    tot = sum(c*fix_ct(t) for t, c in dist.items())
    assert tot % order == 0
    return tot//order

def O_direct(lam):
    n = sum(lam)
    color = []
    for c, a in enumerate(lam): color += [c]*a
    group = [g for g in itertools.permutations(range(n)) if all(color[g[i]] == color[i] for i in range(n))]
    chains = []
    def rec(pi, ch):
        if len(pi) == 1:
            chains.append(tuple(ch)); return
        bl = sorted(pi, key=sorted)
        for i in range(len(bl)):
            for j in range(i+1, len(bl)):
                npi = frozenset(pi - {bl[i], bl[j]}) | {bl[i] | bl[j]}
                rec(npi, ch + [npi])
    rec(frozenset(frozenset([i]) for i in range(n)), [])
    assert len(chains) == M(n)
    seen = set()
    for ch in chains:
        best = min(tuple(frozenset(frozenset(g[i] for i in B) for B in pi) for pi in ch) for g in group) if False else None
        key = min(tuple(tuple(sorted(tuple(sorted(g[i] for i in B)) for B in pi)) for pi in ch) for g in group)
        seen.add(key)
    return len(seen)

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "direct":
        for n in range(1, int(sys.argv[2])+1):
            for lam in partitions(n):
                print(json.dumps(dict(lam=lam, O_direct=O_direct(lam), O_burnside=O_burnside(lam))), flush=True)
    else:
        for n in range(1, int(sys.argv[2])+1):
            for lam in partitions(n):
                print(json.dumps(dict(lam=lam, O=O_burnside(lam))), flush=True)
