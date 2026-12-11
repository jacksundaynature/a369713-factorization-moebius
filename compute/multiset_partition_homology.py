#!/usr/bin/env python3
"""Integral homology of the proper part of the poset of partitions of the multiset {1^a, 2^b}.

The poset V(a,b): multisets of nonzero vectors in N^2 summing to (a,b); x <= y iff y is obtained
from x by repeatedly merging two blocks (adding the vectors).  This is the quotient poset
Pi_{a+b}/(S_a x S_b).  We build the order complex of the open interval (0hat,1hat) and compute its
reduced integral homology exactly (unit-pivot elimination over Z, then Smith form of the rest).

Optionally checks certificates (cycles and cocycles) stored in a JSON file: see check_certificate.
Standard library only.  Usage:
    python3 multiset_partition_homology.py a b [certificate.json]
"""
import sys, json, time
from math import gcd


def vector_partitions(a, b):
    vecs = sorted([(i, j) for i in range(a + 1) for j in range(b + 1) if (i, j) != (0, 0)], reverse=True)
    out = []
    def rec(k, ra, rb, cur):
        if ra == 0 and rb == 0:
            out.append(tuple(cur)); return
        for t in range(k, len(vecs)):
            i, j = vecs[t]
            if i <= ra and j <= rb:
                cur.append(vecs[t]); rec(t, ra - i, rb - j, cur); cur.pop()
    rec(0, a, b, [])
    return out


def proper_part(a, b):
    """Elements of the open interval and the strict order (as sets of elements above each one)."""
    els = vector_partitions(a, b)
    index = {e: n for n, e in enumerate(els)}
    up = [set() for _ in els]                      # covers: merge two blocks
    for n, e in enumerate(els):
        for x in range(len(e)):
            for y in range(x + 1, len(e)):
                m = list(e[:x] + e[x + 1:y] + e[y + 1:]) + [(e[x][0] + e[y][0], e[x][1] + e[y][1])]
                up[n].add(index[tuple(sorted(m, reverse=True))])
    above = [None] * len(els)
    for n in sorted(range(len(els)), key=lambda n: len(els[n])):   # coarse first
        s = set()
        for u in up[n]:
            s.add(u); s |= above[u]
        above[n] = s
    bottom = index[tuple(sorted([(1, 0)] * a + [(0, 1)] * b, reverse=True))]
    top = index[((a, b),)]
    keep = [n for n in range(len(els)) if n not in (bottom, top)]
    return els, keep, above


def order_complex(a, b):
    """Chains of the open interval, listed fine-to-coarse, grouped by dimension."""
    els, keep, above = proper_part(a, b)
    keepset = set(keep)
    succ = {n: sorted(u for u in above[n] if u in keepset) for n in keep}
    chains = {}
    def rec(ch):
        chains.setdefault(len(ch) - 1, []).append(tuple(ch))
        for u in succ[ch[-1]]:
            rec(ch + [u])
    for n in keep:
        rec([n])
    return els, chains


def boundary(chains, d):
    """Boundary matrix C_d -> C_{d-1} as a list of sparse columns {row: coeff}."""
    if d == 0:
        return [{0: 1} for _ in chains[0]]           # augmentation (reduced homology)
    idx = {c: i for i, c in enumerate(chains[d - 1])}
    return [{idx[c[:i] + c[i + 1:]]: (-1) ** i for i in range(len(c))} for c in chains[d]]


def smith_invariants(cols):
    """Rank and nontrivial elementary divisors of an integer matrix given by sparse columns."""
    cols = [dict(c) for c in cols if c]
    rows = {}
    for j, c in enumerate(cols):
        for i in c:
            rows.setdefault(i, set()).add(j)
    alive = set(range(len(cols)))
    rank = 0
    progress = True
    while progress:                                   # eliminate unit pivots, short columns first
      progress = False
      for j in sorted(alive, key=lambda j: len(cols[j])):
        if j not in alive or not cols[j]: continue
        units = [i for i, v in cols[j].items() if v in (1, -1)]
        if not units: continue
        i = min(units, key=lambda i: len(rows[i]))
        progress = True
        piv = cols[j][i]
        for k in list(rows[i]):
            if k == j: continue
            f = cols[k][i] * piv                       # piv = +-1, so f/piv = f*piv
            for r, v in cols[j].items():
                nv = cols[k].get(r, 0) - f * v
                if nv:
                    if r not in cols[k]: rows[r].add(k)
                    cols[k][r] = nv
                else:
                    cols[k].pop(r, None); rows[r].discard(k)
        for r in cols[j]:
            rows[r].discard(j)
        alive.discard(j); cols[j] = {}; rank += 1
        for k in list(rows.get(i, ())):                # the pivot row is now zero elsewhere by column ops
            cols[k].pop(i, None)
        rows[i] = set()
    rest = [cols[j] for j in alive if cols[j]]
    if not rest:
        return rank, []
    ridx = sorted({i for c in rest for i in c})
    pos = {i: t for t, i in enumerate(ridx)}
    M = [[0] * len(rest) for _ in ridx]
    for j, c in enumerate(rest):
        for i, v in c.items():
            M[pos[i]][j] = v
    divs = dense_smith(M)
    return rank + len(divs), [d for d in divs if d > 1]


def dense_smith(M):
    """Diagonal of the Smith normal form (nonzero entries) of a small dense integer matrix."""
    M = [row[:] for row in M]
    m, n = len(M), len(M[0]) if M else 0
    diag, t = [], 0
    while t < min(m, n):
        nz = [(abs(M[i][j]), i, j) for i in range(t, m) for j in range(t, n) if M[i][j]]
        if not nz: break
        _, i, j = min(nz)
        M[t], M[i] = M[i], M[t]
        for row in M: row[t], row[j] = row[j], row[t]
        while True:
            p = M[t][t]; done = True
            for i in range(t + 1, m):
                q = M[i][t] // p
                if q:
                    M[i] = [x - q * y for x, y in zip(M[i], M[t])]
                if M[i][t]:
                    done = False
            for j in range(t + 1, n):
                q = M[t][j] // p
                if q:
                    for row in M: row[j] -= q * row[t]
                if M[t][j]:
                    done = False
            if done:
                bad = [(i, j) for i in range(t + 1, m) for j in range(t + 1, n) if M[i][j] % p]
                if not bad: break
                i, j = bad[0]
                M[t] = [x + y for x, y in zip(M[t], M[i])]
                continue
            nz = [(abs(M[i][j]), i, j) for i in range(t, m) for j in range(t, n)
                  if M[i][j] and (i == t or j == t)]
            _, i, j = min(nz)
            M[t], M[i] = M[i], M[t]
            for row in M: row[t], row[j] = row[j], row[t]
        diag.append(abs(M[t][t])); t += 1
    return diag


def reduced_homology(chains):
    D = max(chains)
    inv = {d: smith_invariants(boundary(chains, d)) for d in range(0, D + 1)}
    H = {}
    for d in range(0, D + 1):
        free = len(chains[d]) - inv[d][0] - (inv[d + 1][0] if d + 1 in inv else 0)
        tors = inv[d + 1][1] if d + 1 in inv else []
        if free or tors:
            H[d] = (free, tors)
    return H


def check_certificate(chains, els, cert):
    """cert: {"dim": k, "cycle": [[chain, coeff],...], "times": m, "witness": [[chain, coeff],...] or null,
    "cocycle": [[chain, coeff],...], "modulus": p or 0}.  Chains are lists of elements written as lists of vectors.
    Checks: boundary(witness) = times * cycle (times*cycle = 0 boundary if witness is null, i.e. cycle is a cycle),
    cocycle vanishes on every boundary (mod modulus; exactly if modulus == 0), and cocycle(cycle) != 0 (mod modulus)."""
    name = {tuple(map(tuple, map(tuple, e))): n for n, e in enumerate(els)}
    enc = lambda ch: tuple(name[tuple(map(tuple, e))] for e in ch)
    k, p = cert["dim"], cert["modulus"]
    red = (lambda v: v % p) if p else (lambda v: v)
    z = {enc(c): v for c, v in cert["cycle"]}
    dz = {}
    for c, v in z.items():
        for i in range(len(c)):
            f = c[:i] + c[i + 1:]; dz[f] = dz.get(f, 0) + (-1) ** i * v
    assert all(v == 0 for v in dz.values()), "cycle is not a cycle"
    if cert.get("witness"):
        dw = {}
        for c, v in cert["witness"]:
            c = enc(c)
            for i in range(len(c)):
                f = c[:i] + c[i + 1:]; dw[f] = dw.get(f, 0) + (-1) ** i * v
        target = {c: cert["times"] * v for c, v in z.items()}
        keys = set(dw) | set(target)
        assert all(dw.get(c, 0) == target.get(c, 0) for c in keys), "witness boundary != times*cycle"
    phi = {enc(c): v for c, v in cert["cocycle"]}
    for c in chains[k + 1]:                            # delta(phi)(c) = phi(boundary c)
        s = sum((-1) ** i * phi.get(c[:i] + c[i + 1:], 0) for i in range(len(c)))
        assert red(s) == 0, "cocycle condition fails"
    val = red(sum(phi.get(c, 0) * v for c, v in z.items()))
    assert val != 0, "cocycle does not detect the cycle"
    return val


if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    els, chains = order_complex(a, b)
    print(f"V({a},{b}): {sum(len(v) for v in chains.values())} simplices, f-vector",
          [len(chains[d]) for d in sorted(chains)])
    if len(sys.argv) > 3:
        cert = json.load(open(sys.argv[3]))
        for c in (cert if isinstance(cert, list) else [cert]):
            v = check_certificate(chains, els, c)
            print(f"certificate in degree {c['dim']} verified (modulus {c['modulus']}, pairing {v},"
                  f" witness multiple {c.get('times')})")
    if "--no-homology" not in sys.argv:
        H = reduced_homology(chains)
        for d in sorted(H):
            free, tors = H[d]
            print(f"  H~_{d} = Z^{free}" + "".join(f" + Z/{t}" for t in tors))
    print(f"time {time.time() - t0:.1f} s")
