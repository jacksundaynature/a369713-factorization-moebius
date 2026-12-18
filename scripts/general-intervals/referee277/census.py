#!/usr/bin/env python3
"""Independent census of reduced sum-free intervals [W,y] of rank 1..3 (referee REF277).
Written from the definitions of paper6 Sections 1-2; does not use the author's code.
Usage: python3 census.py scalar N      (values 1..N, at most 6 blocks)
       python3 census.py vec2 C        (nonzero vectors in N^2, coordinates <= C, at most 6 blocks)
"""
import sys, itertools
from collections import defaultdict, Counter

def add(u, v): return tuple(a + b for a, b in zip(u, v))
def vsum(vs, dim):
    s = (0,) * dim
    for v in vs: s = add(s, v)
    return s

def set_partitions(idx):
    if not idx:
        yield []
        return
    first, rest = idx[0], idx[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i+1:]
        yield [[first]] + p

def canon_part(W, part):
    return tuple(sorted(tuple(sorted(W[i] for i in c)) for c in part))

def analyse(W, y, dim, parts_cache):
    n = len(W)
    reals = set()
    for p in parts_cache[n]:
        sums = sorted(vsum([W[i] for i in c], dim) for c in p)
        if tuple(sums) == y:
            reals.add(canon_part(W, p))
    Wset = set(W)
    M = set()
    for R in reals:
        for C in R:
            if len(C) == 1:
                return None  # a y entry lies in W: not reduced/sum-free
            for k in range(2, len(C) + 1):
                for g in itertools.combinations(C, k):
                    M.add(g)
    for g in M:
        if vsum(g, dim) in Wset:
            return None
    # reduced: automatic once every class of every realization has >= 2 elements
    # elements and families
    elems = set(); fams = set()
    for R in reals:
        per_class = []
        for C in R:
            opts = set()
            for p in set_partitions(list(range(len(C)))):
                parts = [tuple(sorted(C[i] for i in b)) for b in p]
                opts.add(tuple(sorted(parts)))
            per_class.append(list(opts))
        for combo in itertools.product(*per_class):
            allparts = [q for cl in combo for q in cl]
            Z = tuple(sorted(vsum(q, dim) for q in allparts))
            fam = tuple(sorted(q for q in allparts if len(q) >= 2))
            elems.add(Z); fams.add(fam)
    return reals, M, elems, fams

def build_poset(W, elems):
    n = len(W)
    el = sorted(elems, key=lambda Z: (-len(Z), Z))
    ix = {Z: i for i, Z in enumerate(el)}
    up = [set() for _ in el]
    for Z in el:
        L = list(Z)
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                Zp = L[:i] + L[i+1:j] + L[j+1:] + [add(L[i], L[j])]
                Zp = tuple(sorted(Zp))
                if Zp in ix:
                    up[ix[Z]].add(ix[Zp])
    rank = [n - len(Z) for Z in el]
    down = [set() for _ in el]
    for a in range(len(el)):
        for b in up[a]: down[b].add(a)
    return el, rank, up, down

def invariant(P):
    el, rank, up, down = P
    prof = Counter(rank)
    degs = sorted((rank[i], len(up[i]), len(down[i])) for i in range(len(el)))
    return (len(el), tuple(sorted(prof.items())), tuple(degs))

def isomorphic(P, Q):
    _, rP, uP, dP = P; _, rQ, uQ, dQ = Q
    n = len(rP)
    if n != len(rQ): return False
    col = lambda r, u, d, i: (r[i], len(u[i]), len(d[i]))
    order = sorted(range(n), key=lambda i: (rP[i], -len(dP[i])))
    cand = {i: [j for j in range(n) if col(rQ, uQ, dQ, j) == col(rP, uP, dP, i)] for i in range(n)}
    m = {}; used = set()
    def ok(i, j):
        for a in dP[i]:
            if a in m and m[a] not in dQ[j]: return False
        for a in uP[i]:
            if a in m and m[a] not in uQ[j]: return False
        # count consistency for already-mapped neighbours (bijection => equality checked at end)
        return True
    def bt(k):
        if k == n:
            for i in range(n):
                if {m[a] for a in uP[i]} != uQ[m[i]]: return False
            return True
        i = order[k]
        for j in cand[i]:
            if j in used or not ok(i, j): continue
            m[i] = j; used.add(j)
            if bt(k + 1): return True
            del m[i]; used.discard(j)
        return False
    return bt(0)

def signature(P):
    el, rank, up, down = P
    atoms = [i for i in range(len(el)) if rank[i] == 1]
    top = max(rank)
    coat = [i for i in range(len(el)) if rank[i] == top - 1]
    return len(atoms), tuple(sorted(len(down[c]) for c in coat))

def main():
    mode, N = sys.argv[1], int(sys.argv[2])
    if mode == 'scalar':
        vals = [(v,) for v in range(1, N + 1)]; dim = 1
    else:
        vals = [(a, b) for a in range(N + 1) for b in range(N + 1) if (a, b) != (0, 0)]; dim = 2
    parts_cache = {n: [p for p in set_partitions(list(range(n)))] for n in range(2, 7)}
    classes = defaultdict(list)  # rank -> list of (P, rep, data)
    count = Counter(); multi = Counter(); lemma1_fail = 0; lemma2_fail = 0; rho_hist = Counter()
    for n in range(2, 7):
        for W in itertools.combinations_with_replacement(vals, n):
            ys = set()
            for p in parts_cache[n]:
                if any(len(c) < 2 for c in p): continue
                k = len(p)
                if n - k > 3: continue
                ys.add(tuple(sorted(vsum([W[i] for i in c], dim) for c in p)))
            for y in ys:
                res = analyse(W, y, dim, parts_cache)
                if res is None: continue
                reals, M, elems, fams = res
                r = n - len(y)
                rho = len(reals)
                count[r] += 1; rho_hist[(r, n, rho)] += 1
                if rho > 1: multi[r] += 1
                if len(fams) != len(elems) + rho - 1: lemma1_fail += 1
                if r == 3 and n == 6 and rho > 1:
                    if rho != 2: lemma2_fail += 1
                    else:
                        R1, R2 = sorted(reals)
                        if set(R1) & set(R2) or len(set(R1)) < 3 or len(set(R2)) < 3: lemma2_fail += 1
                P = build_poset(W, elems)
                inv = invariant(P)
                found = None
                for c in classes[r]:
                    if c['inv'] == inv and isomorphic(P, c['P']):
                        found = c; break
                if found is None:
                    classes[r].append({'inv': inv, 'P': P, 'rep': (W, y), 'rhos': {rho}, 'n': 1,
                                       'sig': signature(P), 'blocks': {n}})
                else:
                    found['rhos'].add(rho); found['n'] += 1; found['blocks'].add(n)
    print('mode', mode, N)
    for r in (1, 2, 3):
        print(f'rank {r}: intervals {count[r]}, with several realizations {multi[r]}, isomorphism classes {len(classes[r])}')
    print('lemma1 |D|=|[W,y]|+rho-1 failures:', lemma1_fail)
    print('lemma2 (6 blocks rank 3: rho<=2, disjoint pairs, distinct pairs) failures:', lemma2_fail)
    print('max rho by (rank, blocks):', {k: max(v for (r, n, v) in rho_hist if (r, n) == k) for k in {(r, n) for (r, n, _) in rho_hist}})
    for c in classes[3]:
        print('rank3 class: size', len(c['P'][0]), 'sig', c['sig'], 'rho', sorted(c['rhos']), 'blocks', sorted(c['blocks']), 'count', c['n'], 'rep', c['rep'])
    sigs = [c['sig'] for c in classes[3]]
    print('distinct rank-3 signatures:', len(set(sigs)))

if __name__ == '__main__':
    main()
