"""REF272: check of ANS-272 Theorem 6 (Target B) from the definitions of paper 6.
Intervals: integer blocks, every class of every realization has two elements, sum-free, reduced,
>= 2 realizations. For each interval: all automorphisms (backtracking on the Hasse diagram built
by merging two entries), and for each automorphism Phi the atom map psi; we test Definition 1.2
(a),(b),(c) for psi directly and whether the isomorphism induced by psi equals Phi.
Independently, for |M| <= PERM_MAX all bijections M->M are tried as local gluings.
Usage: python3 targetB.py MODE ...   (see main)"""
import sys, random, time
from collections import Counter
from itertools import combinations_with_replacement, permutations

def key(ms): return tuple(sorted(ms))

def msub(a, b):
    c = Counter(a); c.subtract(Counter(b))
    assert min(c.values(), default=0) >= 0
    return key(c.elements())

def contains(big, small):
    cb = Counter(big)
    return all(cb[x] >= n for x, n in Counter(small).items())

def submultisets(ms):
    c = Counter(ms); items = sorted(c); out = [()]
    for i in items:
        out = [o + (i,) * k for o in out for k in range(c[i] + 1)]
    return out

def realizations(W, y):
    """all partitions of W (multiset) into classes with sum multiset y (classes incl. singletons)."""
    out = set()
    def rec(rem, targets, acc):
        if not targets:
            if not rem: out.add(key(acc))
            return
        t = targets[0]
        for s in set(submultisets(rem)):
            if s and sum(s) == t:
                rec(msub(rem, s), targets[1:], acc + [s])
    rec(key(W), sorted(y, reverse=True), [])
    return sorted(out)

_le = {}
def le_top(Z, y):
    k = (Z, y)
    if k not in _le:
        _le[k] = has_real(Z, y)
    return _le[k]

def has_real(Z, y):
    def rec(rem, targets):
        if not targets: return not rem
        t = targets[0]
        for s in set(submultisets(rem)):
            if s and sum(s) == t and rec(msub(rem, s), targets[1:]): return True
        return False
    return rec(Z, sorted(y, reverse=True))

def interval(W, y):
    W = key(W); y = key(y)
    elems = {W}; front = [W]; up = {}
    while front:
        nf = []
        for Z in front:
            ups = set(); seen = set()
            for i in range(len(Z)):
                for j in range(i + 1, len(Z)):
                    p = (Z[i], Z[j])
                    if p in seen: continue
                    seen.add(p)
                    Zl = list(Z); del Zl[j]; del Zl[i]
                    Z2 = key(Zl + [Z[i] + Z[j]])
                    if le_top(Z2, y): ups.add(Z2)
            up[Z] = ups
            for Z2 in ups:
                if Z2 not in elems: elems.add(Z2); nf.append(Z2)
        front = nf
    return elems, up

def automorphisms(elems, up, limit):
    n0 = max(len(e) for e in elems)
    down = {e: set() for e in elems}
    for e, us in up.items():
        for u in us: down[u].add(e)
    rank = {e: n0 - len(e) for e in elems}
    # invariant: rank, #up, #down, multiset of (#up,#down) of neighbours
    inv0 = {e: (rank[e], len(up[e]), len(down[e])) for e in elems}
    inv = {e: (inv0[e], key(inv0[u] for u in up[e]), key(inv0[d] for d in down[e])) for e in elems}
    order = sorted(elems, key=lambda e: (rank[e], e))
    cand = {e: [f for f in elems if inv[f] == inv[e]] for e in elems}
    res = []; nodes = [0]
    def rec(i, mp, used):
        if len(res) > limit: return
        nodes[0] += 1
        if i == len(order):
            res.append(dict(mp)); return
        e = order[i]
        img_down = {mp[d] for d in down[e]}
        for f in cand[e]:
            if f in used: continue
            if img_down != down[f]: continue
            mp[e] = f; used.add(f)
            rec(i + 1, mp, used)
            del mp[e]; used.discard(f)
    rec(0, {}, set())
    # verify each is an automorphism of the cover relation
    for mp in res:
        for e in elems:
            assert {mp[u] for u in up[e]} == up[mp[e]]
    return res

def bracket(W, fam):
    C = []
    for g in fam: C += list(g)
    return key(list(msub(W, key(C))) + [sum(g) for g in fam])

def data(W, y):
    W = key(W)
    reals = realizations(W, y)
    return W, reals

def all_pairs(reals):
    return all(len(cl) == 2 for R in reals for cl in R)

def sub_multisets_of_list(R):
    """all sub-multisets of a multiset of groups R (sorted tuple of groups)."""
    return set(submultisets(R))

def analyse(W, y, perm_max=8, aut_limit=20000):
    W = key(W); y = key(y)
    reals = realizations(W, y)
    if len(reals) < 2 or not all_pairs(reals): return None
    M = sorted({cl for R in reals for cl in R})          # all groups are pairs
    sw = set(W)
    if any(sum(g) in sw for g in M): return None          # sum-free
    # reduced: automatic (every class has two elements)
    D = set()
    for R in reals: D |= sub_multisets_of_list(R)
    Rset = set(reals)
    br = {A: bracket(W, A) for A in D}
    elems, up = interval(W, y)
    assert set(br.values()) == elems, "Lemma 1.1 check failed"
    auts = automorphisms(elems, up, aut_limit)
    if len(auts) > aut_limit: return ('skip', len(M))
    zero = W
    atoms = {bracket(W, (g,)): g for g in M}
    assert len(atoms) == len(M)
    info = Counter()
    good = 0
    for Phi in auts:
        assert Phi[zero] == zero
        psi = {}
        for a, g in atoms.items():
            psi[g] = atoms[Phi[a]]
        ap = lambda fam: key(psi[g] for g in fam)
        # (a): pairs only; check the definition literally for families of size<=2 inside T
        ok_a = True
        for T in M:
            for D1 in M:
                if (contains(T, D1)) != contains(psi[T], psi[D1]): ok_a = False
            for D1 in M:
                for D2 in M:
                    if contains(T, key(D1 + D2)) != contains(psi[T], key(psi[D1] + psi[D2])): ok_a = False
        ok_b = {key(ap(R)) for R in reals} == Rset and len({ap(R) for R in reals}) == len(reals)
        ok_D = {ap(A) for A in D} == D
        Dl = sorted(D)
        ok_c = ok_D and all((br[A] == br[B]) == (br[ap(A)] == br[ap(B)]) for A in Dl for B in Dl)
        induced = ok_D and all(br[ap(A)] == Phi[br[A]] for A in D)
        if ok_a and ok_b and ok_c and induced: good += 1
    nperm = None
    if len(M) <= perm_max:
        nperm = 0
        for perm in permutations(M):
            psi = dict(zip(M, perm))
            ap = lambda fam: key(psi[g] for g in fam)
            if {ap(R) for R in reals} != Rset: continue
            if {ap(A) for A in D} != D: continue
            Dl = sorted(D)
            if all((br[A] == br[B]) == (br[ap(A)] == br[ap(B)]) for A in Dl for B in Dl):
                nperm += 1
    shared = any(set(R1) & set(R2) for i, R1 in enumerate(reals) for R2 in reals[i + 1:])
    repeated = any(len(set(R)) < len(R) for R in reals)
    nontriv_approx = len(D) != len(elems)
    return dict(n_aut=len(auts), n_lg_from_aut=good, n_lg_perm=nperm, n_real=len(reals), M=len(M),
                size=len(elems), shared=shared, repeated=repeated, nonVI=nontriv_approx)

def matchings(W):
    W = list(W)
    if not W: yield []; return
    a = W[0]; seen = set()
    for j in range(1, len(W)):
        if W[j] in seen: continue
        seen.add(W[j])
        rest = W[1:j] + W[j + 1:]
        for m in matchings(rest): yield [(a, W[j])] + m

def run(Ws, tag, tlimit):
    st = Counter(); bad = []; t0 = time.time(); seen = set()
    for W in Ws:
        if time.time() - t0 > tlimit: st['stopped_by_time'] = 1; break
        ys = {key(a + b for a, b in m) for m in matchings(key(W))}
        for y in ys:
            if (key(W), y) in seen: continue
            seen.add((key(W), y))
            r = analyse(W, y)
            if r is None: continue
            if isinstance(r, tuple): st['skipped_large_aut'] += 1; continue
            st['intervals'] += 1
            st['shared_pair'] += r['shared']; st['repeated_pair'] += r['repeated']
            st['nonVI'] += r['nonVI']; st['real>=3'] += r['n_real'] >= 3
            st['aut>1'] += r['n_aut'] > 1
            if r['n_lg_perm'] is not None:
                st['perm_checked'] += 1
                if r['n_lg_perm'] != r['n_lg_from_aut']: bad.append(('perm', W, y, r))
            if r['n_aut'] != r['n_lg_from_aut']: bad.append(('aut', W, y, r))
            if r['n_aut'] != r['n_lg_from_aut']: st['mismatch'] += 1
    print(tag, dict(sorted(st.items())), 'seconds', round(time.time() - t0, 1))
    print('mismatches', len(bad))
    for b in bad[:10]: print(b)
    return st

def main():
    mode = sys.argv[1]
    if mode == 'exh':     # all W of size 2r with values 1..V
        r, V, tl = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
        run(combinations_with_replacement(range(1, V + 1), 2 * r), f'exh r={r} V={V}', tl)
    elif mode == 'rand':  # random W of size 2r with values 1..V
        r, V, N, seed, tl = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
        rng = random.Random(seed)
        Ws = (key(rng.randint(1, V) for _ in range(2 * r)) for _ in range(N))
        run(Ws, f'rand r={r} V={V} N={N} seed={seed}', tl)
    elif mode == 'rand1':  # random W of size 2r, values 1..V, one random pairing -> one y
        r, V, N, seed, tl = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6])
        rng = random.Random(seed)
        st = Counter(); bad = []; t0 = time.time(); seen = set()
        global analyse_perm_max
        for _ in range(N):
            if time.time() - t0 > tl: st['stopped_by_time'] = 1; break
            W = [rng.randint(1, V) for _ in range(2 * r)]
            rng.shuffle(W)
            y = key(W[2 * i] + W[2 * i + 1] for i in range(r))
            W = key(W)
            if (W, y) in seen: continue
            seen.add((W, y))
            res = analyse(W, y, perm_max=7)
            if res is None: continue
            if isinstance(res, tuple): st['skipped_large_aut'] += 1; continue
            st['intervals'] += 1
            st['shared_pair'] += res['shared']; st['repeated_pair'] += res['repeated']
            st['real>=3'] += res['n_real'] >= 3; st['aut>1'] += res['n_aut'] > 1
            if res['n_lg_perm'] is not None:
                st['perm_checked'] += 1
                if res['n_lg_perm'] != res['n_lg_from_aut']: bad.append(('perm', W, y, res))
            if res['n_aut'] != res['n_lg_from_aut']: bad.append(('aut', W, y, res)); st['mismatch'] += 1
        print(f'rand1 r={r} V={V} N={N} seed={seed}', dict(sorted(st.items())), 'seconds', round(time.time() - t0, 1))
        print('mismatches', len(bad))
        for b in bad[:10]: print(b)
    elif mode == 'one':
        W = eval(sys.argv[2]); y = eval(sys.argv[3]); print(analyse(W, y))

if __name__ == '__main__':
    main()
