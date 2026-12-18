"""REF272: isomorphisms between different all-pair intervals (Theorem 6, two sides).
For all W of size 2r with values 1..V and all pairings y, keep sum-free all-pair intervals with
>=2 realizations; bucket by (rank sizes); for pairs in a bucket count isomorphisms and
local gluings psi: M->M' (all bijections, Definition 1.2 (a) trivial for pairs, (b), (c)).
Usage: python3 crossB.py r V TLIMIT"""
import sys, time
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations
from targetB import key, realizations, all_pairs, interval, bracket, submultisets, matchings

def prep(W, y):
    reals = realizations(W, y)
    if len(reals) < 2 or not all_pairs(reals): return None
    M = sorted({cl for R in reals for cl in R})
    if any(sum(g) in set(W) for g in M): return None
    D = set()
    for R in reals: D |= set(submultisets(R))
    elems, up = interval(W, y)
    down = {e: set() for e in elems}
    for e, us in up.items():
        for u in us: down[u].add(e)
    n0 = len(W)
    rs = Counter(n0 - len(e) for e in elems)
    return dict(W=W, y=y, reals=set(reals), M=M, D=D, br={A: bracket(W, A) for A in D},
                elems=elems, up=up, down=down, rs=tuple(sorted(rs.items())))

def isos(P, Q, limit=100000):
    n0P = len(P['W']); n0Q = len(Q['W'])
    def inv(X, n0):
        i0 = {e: (n0 - len(e), len(X['up'][e]), len(X['down'][e])) for e in X['elems']}
        return {e: (i0[e], key(i0[u] for u in X['up'][e]), key(i0[d] for d in X['down'][e])) for e in X['elems']}
    iP = inv(P, n0P); iQ = inv(Q, n0Q)
    order = sorted(P['elems'], key=lambda e: (n0P - len(e), e))
    byinv = defaultdict(list)
    for f in Q['elems']: byinv[iQ[f]].append(f)
    res = []
    def rec(i, mp, used):
        if len(res) > limit: return
        if i == len(order): res.append(dict(mp)); return
        e = order[i]; img = {mp[d] for d in P['down'][e]}
        for f in byinv[iP[e]]:
            if f in used or img != Q['down'][f]: continue
            mp[e] = f; used.add(f); rec(i + 1, mp, used); del mp[e]; used.discard(f)
    rec(0, {}, set())
    return res

def n_lg(P, Q):
    if len(P['M']) != len(Q['M']): return 0
    Dl = sorted(P['D']); n = 0
    for perm in permutations(Q['M']):
        psi = dict(zip(P['M'], perm)); ap = lambda f: key(psi[g] for g in f)
        if {ap(R) for R in P['reals']} != Q['reals']: continue
        if {ap(A) for A in P['D']} != Q['D']: continue
        if all((P['br'][A] == P['br'][B]) == (Q['br'][ap(A)] == Q['br'][ap(B)]) for A in Dl for B in Dl):
            n += 1
    return n

def main():
    r, V, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    t0 = time.time(); items = []
    for W in combinations_with_replacement(range(1, V + 1), 2 * r):
        for y in {key(a + b for a, b in m) for m in matchings(W)}:
            p = prep(W, y)
            if p and len(p['M']) <= 8: items.append(p)
    buckets = defaultdict(list)
    for p in items: buckets[(p['rs'], len(p['M']))].append(p)
    st = Counter(); bad = []
    st['intervals'] = len(items)
    for b, L in buckets.items():
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                if time.time() - t0 > tl: st['stopped_by_time'] = 1; break
                P, Q = L[i], L[j]
                st['pairs_compared'] += 1
                ni = len(isos(P, Q))
                if ni == 0: continue
                st['isomorphic_pairs'] += 1
                nl = n_lg(P, Q)
                if nl != ni: bad.append((P['W'], P['y'], Q['W'], Q['y'], ni, nl)); st['mismatch'] += 1
    print(f'cross r={r} V={V}', dict(sorted(st.items())), 'seconds', round(time.time() - t0, 1))
    print('mismatches', len(bad))
    for x in bad[:10]: print(x)

if __name__ == '__main__':
    main()
