"""Euler characteristics of quotients by colour permutations (brute force).
For a shape lam' with some simple colours and a permutation g of colour
indices (preserving multiplicities), Fix_g = g-invariant elements of V_lam'.
mu_{Fix_g}(0,1) = reduced Euler char of the fixed subcomplex of the order
complex of the proper part."""
import sys, json, itertools, math
import brute

def leq(u, v):
    """u <= v in V: blocks of u can be grouped exactly into blocks of v"""
    u = sorted(u, key=lambda b: -sum(b)); caps = [list(b) for b in v]
    def rec(i):
        if i == len(u):
            return all(not any(c) for c in caps)
        b = u[i]; tried = set()
        for c in caps:
            t = tuple(c)
            if t in tried: continue
            tried.add(t)
            if all(x <= y for x, y in zip(b, c)):
                for k in range(len(b)): c[k] -= b[k]
                ok = rec(i + 1)
                for k in range(len(b)): c[k] += b[k]
                if ok: return True
        return False
    return rec(0)

def act(g, P):
    return tuple(sorted(tuple(v[g[i]] for i in range(len(v))) for v in P))

def fix_mu(lam, g):
    els, _ = brute.elements(tuple(lam))
    fx = [P for P in els if act(g, P) == P]
    fx.sort(key=len, reverse=True)
    mu = {}
    for j, v in enumerate(fx):
        if j == 0:
            mu[v] = 1; continue
        mu[v] = -sum(mu[u] for u in fx[:j] if len(u) > len(v) and leq(u, v))
    top = (tuple(lam),)
    return mu[top], len(fx), len(els)

if __name__ == "__main__":
    lam = tuple(int(x) for x in sys.argv[1].split(','))
    g = tuple(int(x) for x in sys.argv[2].split(','))
    print(fix_mu(lam, g))
