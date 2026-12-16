#!/usr/bin/env python3
"""UP31: coarsening posets C(W) of small multisets W of monomials.

C(W) = the upper interval [x, 1^] of V_s for x with block multiset W: the multisets of
monomials obtained by grouping the blocks of W, ordered by further grouping.  Its Hasse
diagram is the single-merge relation, rank = |W| - #blocks.

Enumerates all W (up to renaming colours) with at most B blocks and total degree at most M,
computes the isomorphism classes of C(W), and compares them with
  inv_full : the relation  a ~ b  <=>  sigma(a) = sigma(b)  on the box [0, m]
             (m = multiplicities of the distinct blocks), up to permuting the distinct blocks
             with equal multiplicity;
  inv_prop : the set of pairs (a, b), a, b nonzero with disjoint supports, a + b < m,
             sigma(a) = sigma(b) (the pairs that make W non-free), up to the same permutations.
Usage: python3 up31.py B M
"""
import sys, itertools, json
from collections import defaultdict

B = int(sys.argv[1]); M = int(sys.argv[2])

def vec_add(u, v):
    return tuple(a + b for a, b in zip(u, v))

def partitions_int(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions_int(n - k, k):
            yield (k,) + rest

def boxes(rem):
    """All nonzero vectors <= rem."""
    for v in itertools.product(*[range(r + 1) for r in rem]):
        if any(v): yield v

def multiset_partitions(rem, maxblock, nblocks):
    """Non-increasing (lex) sequences of nonzero vectors summing to rem, at most nblocks."""
    if not any(rem):
        yield (); return
    if nblocks == 0: return
    for v in boxes(rem):
        if maxblock is not None and v > maxblock: continue
        r2 = tuple(a - b for a, b in zip(rem, v))
        for rest in multiset_partitions(r2, v, nblocks - 1):
            yield (v,) + rest

def canon_colours(W):
    """Canonical form of W under permutations of colours (columns)."""
    c = len(W[0])
    best = None
    for p in itertools.permutations(range(c)):
        w = tuple(sorted((tuple(b[i] for i in p) for b in W), reverse=True))
        if best is None or w < best: best = w
    return best

def all_W():
    seen = set()
    for n in range(1, M + 1):
        for lam in partitions_int(n):
            for W in multiset_partitions(lam, None, B):
                cw = canon_colours(W) if len(lam) <= 6 else W
                if cw in seen: continue
                seen.add(cw)
                yield cw

def coarsening_poset(W):
    start = tuple(sorted(W))
    idx = {start: 0}; elems = [start]; up = [[]]
    i = 0
    while i < len(elems):
        u = elems[i]
        nxt = set()
        for a in range(len(u)):
            for b in range(a + 1, len(u)):
                rest = list(u[:a]) + list(u[a + 1:b]) + list(u[b + 1:])
                v = tuple(sorted(rest + [vec_add(u[a], u[b])]))
                nxt.add(v)
        for v in nxt:
            if v not in idx:
                idx[v] = len(elems); elems.append(v); up.append([])
            up[i].append(idx[v])
        i += 1
    down = [[] for _ in elems]
    for i, l in enumerate(up):
        for j in l: down[j].append(i)
    rank = [len(start) - len(e) for e in elems]
    return elems, up, down, rank

# ---------- poset isomorphism (colour refinement + individualisation) ----------

def refine(graphs, colours):
    """Joint colour refinement on a list of (up, down) graphs; colours: list of lists."""
    while True:
        sigs = []
        for (up, down), col in zip(graphs, colours):
            sigs.append([(col[v], tuple(sorted(col[w] for w in up[v])),
                          tuple(sorted(col[w] for w in down[v]))) for v in range(len(up))])
        allsig = sorted(set(s for sg in sigs for s in sg))
        m = {s: k for k, s in enumerate(allsig)}
        new = [[m[s] for s in sg] for sg in sigs]
        ncls = len(allsig)
        oldn = len(set(c for col in colours for c in col))
        colours = new
        if ncls == oldn:
            return colours

def hist(col):
    h = defaultdict(int)
    for c in col: h[c] += 1
    return h

def iso(P, Q):
    (eP, upP, downP, rP), (eQ, upQ, downQ, rQ) = P, Q
    if len(eP) != len(eQ): return None
    gs = [(upP, downP), (upQ, downQ)]
    cols = refine(gs, [list(rP), list(rQ)])
    return _iso_rec(gs, cols)

def _iso_rec(gs, cols):
    cP, cQ = cols
    if hist(cP) != hist(cQ): return None
    h = hist(cP)
    nonsing = [c for c in h if h[c] > 1]
    if not nonsing:
        f = {v: cQ.index(cP[v]) for v in range(len(cP))}
        upP, upQ = gs[0][0], gs[1][0]
        for v in range(len(cP)):
            if sorted(f[w] for w in upP[v]) != sorted(upQ[f[v]]): return None
        return f
    c = min(nonsing, key=lambda c: (h[c], c))
    v = cP.index(c)
    big = max(max(cP), max(cQ)) + 1
    for w in [i for i in range(len(cQ)) if cQ[i] == c]:
        nP = list(cP); nQ = list(cQ); nP[v] = big; nQ[w] = big
        r = _iso_rec(gs, refine(gs, [nP, nQ]))
        if r is not None: return r
    return None

def wl_hash(P):
    e, up, down, r = P
    col = refine([(up, down)], [list(r)])[0]
    # colours are not canonical across graphs: use a stable signature instead
    sig = [r[v] for v in range(len(e))]
    for _ in range(4):
        sig = [hash((sig[v], tuple(sorted(sig[w] for w in up[v])),
                     tuple(sorted(sig[w] for w in down[v])))) for v in range(len(e))]
    return (len(e), tuple(sorted(sig)))

# ---------- invariants of W ----------

def types(W):
    d = defaultdict(int)
    for b in W: d[b] += 1
    ts = sorted(d)
    return ts, [d[t] for t in ts]

def sigma(ts, a):
    s = tuple(0 for _ in ts[0])
    for t, k in zip(ts, a):
        for _ in range(k): s = vec_add(s, t)
    return s

def perms_preserving(m):
    # all permutations of the distinct blocks; the key below includes the permuted m
    return itertools.permutations(range(len(m)))

def inv_full(W):
    ts, m = types(W)
    box = list(itertools.product(*[range(x + 1) for x in m]))
    cls = defaultdict(list)
    for a in box: cls[sigma(ts, a)].append(a)
    classes = [c for c in cls.values() if len(c) > 1]
    best = None
    for p in perms_preserving(m):
        cc = (tuple(m[p[i]] for i in range(len(m))),
              tuple(sorted(tuple(sorted(tuple(a[p[i]] for i in range(len(m))) for a in c))
                           for c in classes)))
        if best is None or cc < best: best = cc
    return best

def inv_prop(W):
    ts, m = types(W)
    box = [a for a in itertools.product(*[range(x + 1) for x in m]) if any(a)]
    pairs = []
    for a in box:
        for b in box:
            if a < b and all(x == 0 or y == 0 for x, y in zip(a, b)):
                s = tuple(x + y for x, y in zip(a, b))
                if all(x <= y for x, y in zip(s, m)) and s != tuple(m) and sigma(ts, a) == sigma(ts, b):
                    pairs.append((a, b))
    best = None
    for p in perms_preserving(m):
        pp = (tuple(m[p[i]] for i in range(len(m))),
              tuple(sorted(tuple(sorted((tuple(a[p[i]] for i in range(len(m))),
                                         tuple(b[p[i]] for i in range(len(m)))))) for a, b in pairs)))
        if best is None or pp < best: best = pp
    return best

def is_free(W):
    return inv_prop(W)[1] == ()

def main():
    Ws = list(all_W())
    print(f"B={B} M={M}: {len(Ws)} multisets W (up to renaming colours)", flush=True)
    buckets = defaultdict(list)   # hash -> list of (class reps)
    classes = []                  # list of dicts
    for W in Ws:
        P = coarsening_poset(W)
        h = wl_hash(P)
        found = None
        for ci in buckets[h]:
            if iso(classes[ci]['P'], P) is not None:
                found = ci; break
        if found is None:
            found = len(classes)
            classes.append({'P': P, 'Ws': []})
            buckets[h].append(found)
        classes[found]['Ws'].append(W)
    print(f"{len(classes)} isomorphism classes of C(W)", flush=True)
    out = []
    nfull = nprop = 0
    for c in classes:
        invf = set(inv_full(W) for W in c['Ws'])
        invp = set(inv_prop(W) for W in c['Ws'])
        frees = [is_free(W) for W in c['Ws']]
        if len(invf) > 1: nfull += 1
        if len(invp) > 1: nprop += 1
        out.append({'size': len(c['P'][0]), 'n_W': len(c['Ws']),
                    'Ws': [[list(b) for b in W] for W in c['Ws']],
                    'n_inv_full': len(invf), 'n_inv_prop': len(invp),
                    'free': [any(frees), not all(frees)],
                    'mus': sorted(set(tuple(sorted(types(W)[1], reverse=True)) for W in c['Ws']))})
    print(f"classes with >1 inv_full: {nfull}; with >1 inv_prop: {nprop}")
    # inv_prop -> C: is C determined by inv_prop?  (same inv_prop, different classes)
    byinv = defaultdict(set)
    for ci, c in enumerate(classes):
        for W in c['Ws']: byinv[inv_prop(W)].add(ci)
    bad = {k: v for k, v in byinv.items() if len(v) > 1}
    print(f"inv_prop values: {len(byinv)}; inv_prop values spread over >1 C-class: {len(bad)}")
    byinvf = defaultdict(set)
    for ci, c in enumerate(classes):
        for W in c['Ws']: byinvf[inv_full(W)].add(ci)
    badf = {k: v for k, v in byinvf.items() if len(v) > 1}
    print(f"inv_full values: {len(byinvf)}; spread over >1 C-class: {len(badf)}")
    json.dump(out, open(f"classes_B{B}_M{M}.json", "w"))
    # report classes where inv_prop is not determined (C does not determine inv_prop)
    for c in out:
        if c['n_inv_prop'] > 1:
            print('C-class size', c['size'], 'mus', c['mus'], 'free/nonfree', c['free'],
                  'Ws', c['Ws'][:6])

if __name__ == '__main__':
    main()
