"""REF274: checks of ANS-274 (Theorem 5, Lemmas 1-4, Theorem 6) from the definitions of paper 6, Section 1.
usage: python3 check274.py line|plane B NMIN NMAX [cross]
All sum-free (W,y), NMIN..NMAX blocks, values 1..B (or nonzero vectors in {0..B}^2), that are not
value-injective. Standard library only; core.py is a copy of claude/REF273/core273.py (our own code)."""
import sys
import time
import resource
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from core import *

T0 = time.time()
mode, B, NMIN, NMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
CROSS = 'cross' in sys.argv[5:]
LIMIT = 560
if mode == 'line':
    vals, c = [(i,) for i in range(1, B + 1)], 1
else:
    vals, c = [(i, j) for i in range(B + 1) for j in range(B + 1) if i or j], 2

cnt = Counter()
mism = Counter()
examples = {}


def note(tag, *a):
    mism[tag] += 1
    if mism[tag] <= 3:
        print(tag, *a, flush=True)


def nontriv(R):
    return key(cl for cl in R if len(cl) >= 2)


def merged_count(P, Z):
    return sum(1 for v in Z if v not in P.Wset)


def lemma1_a(P, Q, psi):
    """Definition 1.2(a) for psi (via families_in, which lists all packings into T)."""
    for T in P.M:
        F = {key(psi[g] for g in f) for f in P.families_in(T)}
        if F != Q.families_in(psi[T]):
            return False
    return True


def pair_only(P, i):
    # no simple triple below (by order) <=> represented by pairs
    return True


def check_iso(P, Q, th, tag):
    """th: list mapping element indices of P to Q (an order isomorphism)."""
    cnt[tag + 'isos'] += 1
    psi = psi_of_iso(P, Q, th)
    if psi is None:
        return
    cnt[tag + 'SP'] += 1
    # Lemma 1: (a) from simple preservation alone
    if not lemma1_a(P, Q, psi):
        note('LEMMA1_FAIL', P.W, P.y, Q.W, Q.y)
    # Lemma 2: m preserved
    for i, Z in enumerate(P.elems):
        if merged_count(P, Z) != merged_count(Q, Q.elems[th[i]]):
            note('LEMMA2_FAIL', P.W, P.y, Z)
            break
    D = P.D()
    DQ = Q.D()
    # Lemma 3: pair families
    for A in D:
        if A and all(len(g) == 2 for g in A):
            BA = key(psi[g] for g in A)
            if BA not in DQ or th[P.idx[P.bracket(A)]] != Q.idx[Q.bracket(BA)]:
                note('LEMMA3_FAIL', P.W, P.y, A)
                break
    RP = {nontriv(R) for R in P.reals}
    RQ = {nontriv(R) for R in Q.reals}
    img = {key(psi[g] for g in R) for R in RP}
    fwd = img <= RQ
    rp = img == RQ
    loc = is_local(P, Q, psi)
    if fwd:
        cnt[tag + 'SP_fwd'] += 1
    if fwd and not rp:
        cnt[tag + 'SP_fwd_not_RP'] += 1
        note('FWD_NOT_RP', P.W, P.y, Q.W, Q.y)
    if rp:
        cnt[tag + 'SP_RP'] += 1
        # (18): Phi([A]) = [psi_* A] for every A in D
        ok18 = True
        for A in D:
            BA = key(psi[g] for g in A)
            if BA not in DQ or th[P.idx[P.bracket(A)]] != Q.idx[Q.bracket(BA)]:
                ok18 = False
                break
        if not ok18:
            note('EQ18_FAIL', P.W, P.y, Q.W, Q.y)
        if not loc:
            note('THM5_FAIL', P.W, P.y, Q.W, Q.y)
        if loc and ok18:
            cnt[tag + 'SP_RP_local_and_induces'] += 1
    if loc:
        cnt[tag + 'local'] += 1
        if not rp:
            note('LOCAL_NOT_RP', P.W, P.y)


def lemma4(P):
    """direct test of Lemma 4 on all families B in D."""
    D = P.D()
    rk = P.rank
    wv = sorted(set(P.W))
    for Bf in D:
        if len(Bf) < 2 or max(len(g) for g in Bf) < 3:
            continue
        Y = P.idx[P.bracket(Bf)]
        # formal splits
        lows = set()
        for k, g in enumerate(Bf):
            rest = list(Bf[:k] + Bf[k + 1:])
            for s in submultisets(g):
                if 0 < len(s) < len(g):
                    s2 = msub(g, s)
                    if s > s2:
                        continue
                    fam = key(rest + [h for h in (s, s2) if len(h) >= 2])
                    lows.add(P.idx[P.bracket(fam)])
        common = None
        for L in lows:
            common = set(P.up[L]) if common is None else common & P.up[L]
        for X in common:
            if X == Y or merged_count(P, P.elems[X]) != len(Bf):
                continue
            cnt['lemma4_strict'] += 1
            # predictions
            pred = set()
            groups = Counter(Bf)
            trip = [g for g in Bf if len(g) == 3]
            pairs = [g for g in Bf if len(g) == 2]
            others = [g for g in Bf if len(g) not in (2, 3)]
            if not others and trip and len(set(trip)) == 1 and len(set(trip[0])) == 1:
                a = trip[0][0]
                t = len(trip)
                a3 = (a, a, a)
                if not pairs:
                    if t >= 2:
                        pred.add(P.bracket(key([a3] * (t - 2) + [(a, a), (a, a, a, a)])))
                    for x in wv:
                        if x != a:
                            pred.add(P.bracket(key([a3] * (t - 1) + [key((a, a, x))])))
                            if t >= 2:
                                pred.add(P.bracket(key([a3] * (t - 2) + [(a, a), key((a, a, a, x))])))
                elif len(set(pairs)) == 1 and a in pairs[0] and len(set(pairs[0])) == 2:
                    b = [v for v in pairs[0] if v != a][0]
                    k = len(pairs)
                    for x in wv:
                        if x != a and x != b and add(b, x) == add(a, a):
                            pred.add(P.bracket(key([a3] * (t - 1) + [pairs[0]] * (k - 1) + [(a, a), key((a, b, x))])))
            if P.elems[X] not in pred:
                note('LEMMA4_FAIL', P.W, P.y, Bf, P.elems[X])
            else:
                cnt['lemma4_predicted'] += 1


def thm6_class(P):
    """returns (in class of Theorem 6, no mono triple, all triples 3 distinct values)"""
    if not P.reduced or max(rk for rk in P.rank) > 4:
        return None
    if not all(len(cl) in (2, 3) for R in P.reals for cl in R):
        return None
    trip = [g for g in P.M if len(g) == 3]
    nomono = all(len(set(g)) > 1 for g in trip)
    distinct = all(len(set(g)) == 3 for g in trip)
    return nomono, distinct


store = defaultdict(list)
for n in range(NMIN, NMAX + 1):
    for W in combinations_with_replacement(vals, n):
        if time.time() - T0 > LIMIT:
            print('TIMEOUT at n', n, W)
            print('COUNTS', dict(cnt)); print('MISMATCHES', dict(mism)); sys.exit(1)
        tops = defaultdict(list)
        for R in all_multipartitions(W):
            tops[key(vsum(cl, c) for cl in R)].append(R)
        for y, rs in tops.items():
            M = groups_M(rs)
            if any(vsum(g, c) in W for g in M):
                continue
            if len(rs) < 2:
                P = Interval(W, y, c, rs)
                if P.value_injective():
                    continue
            else:
                P = Interval(W, y, c, rs)
            cnt['intervals'] += 1
            maxcl = max(len(cl) for R in rs for cl in R)
            cnt['maxclass_%d' % maxcl] += 1
            if len(rs) >= 2:
                cnt['ge2_realizations'] += 1
                if maxcl >= 4:
                    cnt['big_ge2_realizations'] += 1
            lemma4(P)
            auts = isomorphisms(P, P)
            tag = 'aut_' if maxcl <= 3 else 'aut_big_'
            for a in auts:
                check_iso(P, P, a, tag)
            t6 = thm6_class(P)
            if t6 is not None:
                cnt['thm6_class'] += 1
                for a in auts:
                    psi = psi_of_iso(P, P, a)
                    if t6[1]:
                        cnt['thm6_distinct_auts'] += 1
                        if psi is None or not is_local(P, P, psi):
                            note('THM6_DISTINCT_FAIL', P.W, P.y)
                    if t6[0] and psi is not None:
                        cnt['thm6_nomono_SP_auts'] += 1
                        if not is_local(P, P, psi):
                            note('THM6_NOMONO_FAIL', P.W, P.y)
            if CROSS:
                sig = (P.size(), P.rank_sizes(),
                       tuple(sorted((P.rank[i], len(P.up[i]), len(P.dn[i])) for i in range(P.size()))))
                store[sig].append((W, y))
    print('completed_n', n, round(time.time() - T0, 1), dict(cnt), flush=True)

if CROSS:
    for sig, lst in store.items():
        if len(lst) < 2:
            continue
        if time.time() - T0 > LIMIT:
            print('TIMEOUT in cross'); break
        objs = [Interval(W, y, c) for W, y in lst]
        # all ordered pairs if the class is small, else a star around the first one
        pairs = [(i, j) for i in range(len(objs)) for j in range(len(objs)) if i != j] if len(objs) <= 6 \
            else [(i, 0) for i in range(1, len(objs))] + [(0, i) for i in range(1, len(objs))]
        for i, j in pairs:
            P, Q = objs[i], objs[j]
            isos = isomorphisms(P, Q)
            if isos:
                cnt['cross_iso_pairs'] += 1
                if len(P.reals) != len(Q.reals):
                    cnt['cross_iso_pairs_diff_num_realizations'] += 1
                    if any(psi_of_iso(P, Q, th) is not None for th in isos):
                        cnt['cross_iso_pairs_diff_num_realizations_SP'] += 1
                        note('DIFF_R_SP', P.W, P.y, Q.W, Q.y)
            maxcl = max(len(cl) for R in P.reals + Q.reals for cl in R)
            tag = 'cross_' if maxcl <= 3 else 'cross_big_'
            for th in isos:
                check_iso(P, Q, th, tag)
            t6p, t6q = thm6_class(P), thm6_class(Q)
            if t6p is not None and t6q is not None:
                for th in isos:
                    psi = psi_of_iso(P, Q, th)
                    if t6p[1] and t6q[1]:
                        cnt['thm6_distinct_cross'] += 1
                        if psi is None or not is_local(P, Q, psi):
                            note('THM6_DISTINCT_CROSS_FAIL', P.W, P.y, Q.W, Q.y)
                    if t6p[0] and t6q[0] and psi is not None:
                        cnt['thm6_nomono_SP_cross'] += 1
                        if not is_local(P, Q, psi):
                            note('THM6_NOMONO_CROSS_FAIL', P.W, P.y, Q.W, Q.y)

print('COUNTS', dict(sorted(cnt.items())))
print('MISMATCHES', dict(mism))
print('SECONDS', round(time.time() - T0, 3))
print('MAXRSS', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
