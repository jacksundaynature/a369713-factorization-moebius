#!/usr/bin/env python3
"""UP31, faster complete enumeration of additive structures (same method as up32.py).

V = ker(sigma) is stored by an integer matrix N whose rows span V^perp; V cap D = {d : N d = 0}.
Adding a vector v to V replaces N by an integer basis of {zN : z.(Nv) = 0}.
Validity (realisable by monomials): V^perp contains a strictly positive vector (Stiemke), and
no column of N repeats (e_i - e_j not in V).
Traces are deduplicated by their raw bitmask; all permuted copies (permutations of the distinct
blocks preserving m) of a new trace are stored, so canonical forms are computed once per class.
Usage: python3 up33.py B [only_n]
"""
import sys, itertools, json, time
from fractions import Fraction
from math import gcd, lcm
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
Barg = sys.argv[1]; only_n = int(sys.argv[2]) if len(sys.argv) > 2 else None
sys.argv = [sys.argv[0], Barg, '0']
from up31 import coarsening_poset, iso, wl_hash, is_free, types

B = int(Barg)

def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0:
        yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in parts(n - k, k): yield (k,) + r

def reduce_rows(N):
    out = []
    for r in N:
        g = 0
        for x in r: g = gcd(g, int(x))
        if g: out.append([int(x) // g for x in r])
    return np.array(out, dtype=np.int64) if out else np.zeros((0, N.shape[1]), dtype=np.int64)

def add_vector(N, v):
    w = N @ v
    j = int(np.flatnonzero(w)[0])
    rows = []
    for i in range(len(w)):
        if i == j: continue
        z = np.zeros(len(w), dtype=np.int64); z[i] = w[j]; z[j] = -w[i]
        rows.append(z @ N)
    return reduce_rows(np.array(rows, dtype=np.int64)) if rows else np.zeros((0, N.shape[1]), dtype=np.int64)

def positive_in_rowspace(N):
    d, k = N.shape
    if d == 0: return None
    c = np.zeros(d + 1); c[-1] = -1
    A = np.hstack([-N.T.astype(float), np.ones((k, 1))])
    res = linprog(c, A_ub=A, b_ub=np.zeros(k), bounds=[(-10, 10)] * d + [(None, 1)], method='highs')
    if res.status != 0 or res.x[-1] <= 1e-9: return None
    return res.x[:d]

def valid(N):
    k = N.shape[1]
    cols = {tuple(N[:, i]) for i in range(k)}
    if len(cols) < k: return False
    return positive_in_rowspace(N) is not None

def representative_cols(N):
    d, k = N.shape
    zf = positive_in_rowspace(N)
    for den in (10, 100, 1000, 10000):
        z = [Fraction(x).limit_denominator(den) for x in zf]
        p = [sum(z[j] * int(N[j][i]) for j in range(d)) for i in range(k)]
        if all(x > 0 for x in p): break
    rows = [p]
    for j in range(d):
        cst = 1 + max(Fraction(abs(int(N[j][i]))) / p[i] for i in range(k))
        rows.append([cst * p[i] + int(N[j][i]) for i in range(k)])
    L = 1
    for r in rows:
        for x in r: L = lcm(L, x.denominator)
    rows = [[int(x * L) for x in r] for r in rows]
    return [[rows[a][i] for a in range(len(rows))] for i in range(k)]

def representative(N, m):
    d, k = N.shape
    zf = positive_in_rowspace(N)
    for den in (10, 100, 1000, 10000):
        z = [Fraction(x).limit_denominator(den) for x in zf]
        p = [sum(z[j] * int(N[j][i]) for j in range(d)) for i in range(k)]
        if all(x > 0 for x in p): break
    assert all(x > 0 for x in p)
    rows = [p]
    for j in range(d):
        cst = 1 + max(Fraction(abs(int(N[j][i]))) / p[i] for i in range(k))
        rows.append([cst * p[i] + int(N[j][i]) for i in range(k)])
    L = 1
    for r in rows:
        for x in r: L = lcm(L, x.denominator)
    rows = [[int(x * L) for x in r] for r in rows]
    cols = [tuple(rows[a][i] for a in range(len(rows))) for i in range(k)]
    # check kernel
    M = np.array(rows, dtype=object)
    W = []
    for i in range(k): W += [cols[i]] * m[i]
    return tuple(sorted(W, reverse=True))

def pair_data(m, Didx, perms):
    k = len(m)
    box = [a for a in itertools.product(*[range(x + 1) for x in m]) if any(a)]
    pairs = []
    for a in box:
        for b in box:
            if a < b and all(x == 0 or y == 0 for x, y in zip(a, b)):
                s_ = tuple(x + y for x, y in zip(a, b))
                if all(x <= y for x, y in zip(s_, m)) and s_ != tuple(m):
                    pairs.append((a, b))
    pidx = {pr: i for i, pr in enumerate(pairs)}
    pd = np.array([Didx[tuple(x - y for x, y in zip(a, b))] for a, b in pairs], dtype=np.int64)
    pp = []
    for p in perms:
        row = []
        for a, b in pairs:
            a2 = tuple(a[p[i]] for i in range(k)); b2 = tuple(b[p[i]] for i in range(k))
            row.append(pidx[(min(a2, b2), max(a2, b2))])
        pp.append(row)
    return pairs, pd, np.array(pp, dtype=np.int64)

def inv_key(mask, pd, pp):
    pm = mask[pd] if len(pd) else np.zeros(0, bool)
    if len(pd) == 0: return b''
    arr = np.packbits(pm[pp], axis=1)
    return min(r.tobytes() for r in arr)

def main():
    t0 = time.time()
    reps = {}
    ntr = 0
    ns = [only_n] if only_n else range(1, B + 1)
    for n in ns:
        for m in parts(n):
            k = len(m)
            D = np.array([d for d in itertools.product(*[range(-x, x + 1) for x in m]) if any(d)],
                         dtype=np.int64)
            Didx = {tuple(d): i for i, d in enumerate(D)}
            D_half = [d for d in D if d[np.flatnonzero(d)[0]] > 0]
            perms = [p for p in itertools.permutations(range(k)) if all(m[p[i]] == m[i] for i in range(k))]
            permidx = np.array([[Didx[tuple(d[list(p)])] for d in D] for p in perms], dtype=np.int64)
            raw = set(); canon = set()
            def canon_key(mask):
                arr = np.packbits(mask[permidx], axis=1)
                return min(r.tobytes() for r in arr)
            def register(mask):
                # returns True if the trace is new up to the permutations
                rk = np.packbits(mask).tobytes()
                if rk in raw: return False
                raw.add(rk)
                ck = canon_key(mask)
                if ck in canon: return False
                canon.add(ck); return True
            N0 = np.eye(k, dtype=np.int64)
            mask0 = np.all(D @ N0.T == 0, axis=1)
            register(mask0)
            queue = [N0]; good = [(N0, mask0)]
            while queue:
                N = queue.pop()
                for v in D_half:
                    if not np.any(N @ v): continue
                    N2 = add_vector(N, v)
                    mask = np.all(D @ N2.T == 0, axis=1) if len(N2) else np.ones(len(D), bool)
                    if not register(mask): continue
                    if len(N2) == 0 or not valid(N2): continue
                    queue.append(N2); good.append((N2, mask))
            ntr += len(good)
            pairs, pd, pp = pair_data(m, Didx, perms)
            for N, mask in good:
                ip = (m, inv_key(mask, pd, pp))
                if ip not in reps:
                    W = representative(N, m)
                    reps[ip] = W
                    # sanity: the kernel of the representative restricted to D is the trace
                    T = np.array(representative_cols(N), dtype=object)
                    vals = D.astype(object) @ T
                    zero = np.array([all(x == 0 for x in row) for row in vals])
                    assert np.array_equal(zero, mask), m
            print(f"m={m}: {len(good)} traces, reps so far {len(reps)}, {time.time()-t0:.0f}s", flush=True)
    print(f"B={B}: {ntr} realizable traces, {len(reps)} distinct inv_prop", flush=True)
    buckets = defaultdict(list); classes = []
    for ip, W in reps.items():
        P = coarsening_poset(W); h = wl_hash(P)
        found = None
        for ci in buckets[h]:
            if iso(classes[ci]['P'], P) is not None: found = ci; break
        if found is None:
            found = len(classes); classes.append({'P': P, 'items': []}); buckets[h].append(found)
        classes[found]['items'].append((ip, W))
    print(f"{len(classes)} isomorphism classes of C(W), {time.time()-t0:.0f}s", flush=True)
    out = []
    for c in classes:
        frees = [is_free(W) for _, W in c['items']]
        out.append({'size': len(c['P'][0]), 'n_inv': len(c['items']),
                    'k': len(c['items'][0][1]),
                    'free': [any(frees), not all(frees)],
                    'items': [[list(ip[0]), [list(b) for b in W]] for ip, W in c['items']]})
    tag = f"B{B}" + (f"_n{only_n}" if only_n else "")
    json.dump(out, open(f"classes33_{tag}.json", "w"))
    for c in out:
        if c['n_inv'] > 1:
            print('class size', c['size'], '|W|', c['k'], 'free/nonfree', c['free'], 'n_inv', c['n_inv'])
            for it in c['items']: print('    ', it)
    print('classes with both free and non-free W:', sum(1 for c in out if c['free'][0] and c['free'][1]))
    byk = defaultdict(lambda: [0, 0, 0, 0])
    for c in out:
        s = byk[c['k']]; s[0] += 1; s[1] += c['n_inv']; s[2] += c['free'][0]; s[3] += c['free'][1]
    for k in sorted(byk): print('|W|', k, 'classes, inv_prop, free classes, nonfree classes:', byk[k])

if __name__ == '__main__':
    main()
