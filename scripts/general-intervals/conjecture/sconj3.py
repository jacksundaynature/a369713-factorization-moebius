# Updated conjecture S (weak SF, factor conditions P1-P3) and S' (R2/product rewriting inside
# coincidence parts).  Builds on sconj / sconj2.
import itertools
from collections import Counter, defaultdict
from sconj import *
import sconj2
from sconj2 import (Struct, find_psi, Mval, inert_values, sub_mset_splits, normal_form,
                    interval_from_monos, mono_of_group, sum_condition)

def weak_sf(I, M=None):
    if M is None:
        M = Mval(I)
    Wv = set(I.W)
    return all(vsum(t, I.dim) not in Wv for t in M)

def hyp_weak(I):
    return (not inert_values(I)) and weak_sf(I)

def hyp_strong(I):
    return (not inert_values(I)) and sum_condition(I)

# ---------- factor split by P1-P3 ----------
def _p3(J):
    d = {}
    for f in J.fam:
        key = tuple(sorted(vsum(g, J.dim) for g in f))
        un = tuple(sorted(x for g in f for x in g))
        if d.setdefault(key, un) != un:
            return False
    return True

import os
P3MODE = os.environ.get("P3MODE", "INJ")
P2ON = os.environ.get("P2ON", "1") == "1"

def _delta(J):
    groups = defaultdict(set)
    for f in J.fam:
        key = tuple(sorted(vsum(g, J.dim) for g in f))
        groups[key].add(tuple(sorted(x for g in f for x in g)))
    D = set()
    for key, cs in groups.items():
        cs = list(cs)
        for a in cs:
            for b in cs:
                if a != b:
                    c = Counter(a); c.subtract(Counter(b))
                    D.add(tuple(sorted((k, m) for k, m in c.items() if m)))
    return D

SANITY = {'p_split_not_product': []}

def factorize_P(I):
    for (y1, y2) in sub_mset_splits(I.y):
        common = None
        for R in I.reals:
            c1 = Counter(y1)
            byv = defaultdict(list)
            for (v, g) in R:
                byv[v].append(g)
            opts = []
            for v, gs in byv.items():
                k = c1.get(v, 0)
                opts.append(set(tuple(sorted(sum((list(gs[i]) for i in comb), []))) for comb in itertools.combinations(range(len(gs)), k)))
            here = set(tuple(sorted(sum((list(c) for c in combo), []))) for combo in itertools.product(*opts))
            common = here if common is None else (common & here)
            if not common:
                break
        for W1 in sorted(common or []):
            W2 = msub(I.W, W1)
            if not W1 or not W2:
                continue
            I1 = Interval(W1, y1); I2 = Interval(W2, y2)
            s1 = set(vsum(t, I.dim) for t in Mval(I1)); s2 = set(vsum(t, I.dim) for t in Mval(I2))
            if P3MODE == "INJ":
                # (P1) + natural map (z1,z2) -> z1+z2 injective (sizes multiply; map is onto under P1)
                if len(I1.Z) * len(I2.Z) != len(I.Z):
                    continue
                if len(I1.Z) * len(I2.Z) != len(I.Z) or find_iso(ProdPoset(I1, I2), I) is None:
                    SANITY['p_split_not_product'].append((I.W, I.y, W1, y1))
                return factorize_P(I1) + factorize_P(I2)
            if P2ON and (s1 & s2):
                continue
            if P3MODE == "P3":
                if not (_p3(I1) and _p3(I2)):
                    continue
            else:
                if _delta(I1) & _delta(I2):
                    continue
            # sanity: P-split should give an abstract product
            if len(I1.Z) * len(I2.Z) != len(I.Z) or find_iso(ProdPoset(I1, I2), I) is None:
                SANITY['p_split_not_product'].append((I.W, I.y, W1, y1))
            return factorize_P(I1) + factorize_P(I2)
    return [I]

def factorize_any(I, mode):
    return factorize_P(I) if mode == 'P' else sconj2.factorize(I)

# ---------- rewriting for S' ----------
def fixed_groups(I):
    """(b, G) such that every realization contains group G with value b"""
    sets = None
    for R in I.reals:
        here = set(R)
        sets = here if sets is None else sets & here
    return sorted(sets or [])

SEP_COND = True
CPRIME = True        # condition (C'): (C1)(C2')(C3) also on the rewritten side
CPRIME_FAIL = []
PRODUCT_RULE = True

def separated(I, G, shared):
    """sums of sub-multisets of G (size>=2, not 'shared') never equal sums of M_val elements not inside G"""
    if not SEP_COND:
        return True
    sG = set(vsum(t, I.dim) for t in sub_msets(G, 2) if t != shared)
    for T in Mval(I):
        if not mle(T, G) and vsum(T, I.dim) in sG:
            return False
    return True

def find_rewrite(I):
    """returns (rule, new W, new y) for the first applicable rewrite, or None"""
    for (b, G) in fixed_groups(I):
        c = Counter(G)
        if len(G) < 3:
            continue
        others_all = []
        for R in I.reals:
            gs = [g for (v, g) in R]
            gs.remove(G)  # remove one copy
            others_all.append(gs)
        # R2: G = u^k v^eps, k in {3,4}
        us = [x for x, m in c.items() if m >= 2]
        if len(us) == 1:
            u = us[0]; k = c[u]
            rest = [x for x in c if x != u]
            if k in (3, 4) and (not rest or (len(rest) == 1 and c[rest[0]] == 1)):
                if all(Counter(H)[u] <= 1 for gs in others_all for H in gs) and separated(I, G, tuple(sorted([u] + rest)) if rest else None):
                    newG1 = (u, u)
                    newG2 = tuple(sorted([u] * (k - 1) + rest))
                    W2 = tuple(sorted(I.W + (u,)))
                    y2 = list(I.y); y2.remove(b)
                    y2 += [vsum(newG1, I.dim), vsum(newG2, I.dim)]
                    if CPRIME:
                        nxt = Interval(W2, tuple(sorted(y2)))
                        pc = post_check(nxt, [(u, u), newG2], u)
                        if not all(pc[:3]):
                            CPRIME_FAIL.append((I.W, I.y, W2, tuple(sorted(y2)), pc))
                            continue
                    return ('R2', W2, tuple(sorted(y2)), u, k, rest)
        # product rule: G = u^2 v isolated (shares <=1 block with every other group)
        if PRODUCT_RULE and len(G) == 3 and sorted(c.values()) == [1, 2]:
            u = [x for x in c if c[x] == 2][0]; v = [x for x in c if c[x] == 1][0]
            if all(sum((Counter(H) & c).values()) <= 1 for gs in others_all for H in gs) and separated(I, G, None):
                W2 = tuple(sorted(I.W + (u,)))
                y2 = list(I.y); y2.remove(b)
                y2 += [vsum((u, u), I.dim), vsum((u, v), I.dim)]
                return ('P', W2, tuple(sorted(y2)))
    return None

REWRITE_LOG = []
POSTCHECK = []   # (rule, W, y, W', y', ok_C1, ok_C2', ok_C3, ok_SF, iso)

def post_check(nxt, newgroups, u):
    """conditions on the rewritten side: every realization contains the new groups (C1'),
    other groups contain u at most once (C2'), separation (C3'), weak SF"""
    ok1 = True; ok2 = True
    for R in nxt.reals:
        gs = [g for (_, g) in R]
        for h in newgroups:
            if h in gs: gs.remove(h)
            else: ok1 = False
        if any(Counter(H)[u] > 1 for H in gs): ok2 = False
    inside = lambda T: any(mle(T, h) for h in newgroups)
    sG = set()
    for h in newgroups:
        for t in sub_msets(h, 2):
            if not (len(t) == 2 and t[0] != t[1]):   # exclude the shared pair {u,v}
                sG.add(vsum(t, nxt.dim))
    ok3 = all(vsum(T, nxt.dim) not in sG for T in Mval(nxt) if not inside(T))
    return ok1, ok2, ok3, weak_sf(nxt)

def normalize_Sprime(I, check_iso=True, maxsteps=20):
    cur = I
    for _ in range(maxsteps):
        if cur.coincidence_free:
            return cur
        r = find_rewrite(cur)
        if r is None:
            return cur
        nxt = Interval(r[1], r[2])
        if r[0] == 'R2':
            u = r[3]; k = r[4]; rest = r[5]
            pc = post_check(nxt, [(u, u), tuple(sorted([u] * (k - 1) + rest))], u)
            isok = len(nxt.Z) == len(cur.Z) and find_iso(cur, nxt) is not None
            POSTCHECK.append((r[0], cur.W, cur.y, r[1], r[2]) + pc + (isok,))
        if check_iso:
            ok = len(nxt.Z) == len(cur.Z) and find_iso(cur, nxt) is not None
            REWRITE_LOG.append((r[0], cur.W, cur.y, r[1], r[2], ok))
        cur = nxt
    return cur

def conj_data2(I, fmode='P', sprime=False):
    if sprime:
        I = normalize_Sprime(I)
    out = []
    for F in factorize_any(I, fmode):
        if F.coincidence_free:
            vals = sorted(set(F.W))
            colours = {v: k for k, v in enumerate(vals)}
            rf = list(F.real_fams)[0]
            monos = [dict(mono_of_group(g, colours)) for g in rf]
            N = normal_form(monos)
            F2 = interval_from_monos(N)
            for G in factorize_any(F2, fmode):
                out.append(('N', Struct(G)))
        else:
            if sprime:
                F = normalize_Sprime(F)
                if F.coincidence_free:
                    out += conj_data2(F, fmode, False)
                    continue
            out.append(('raw', Struct(F)))
    return out
