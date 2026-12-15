"""Test of Lemma B of ANS-217 (isolated-value recoding), independent code.

usage: python3 chk_B.py exh "(5,2)"            all W <= v, all core values c of W
       python3 chk_B.py rnd "(7,2,2)" N seed
Core coordinates = those of multiplicity >= 3.  For every core value c (any mass) occurring as a
core projection of a block of W, decide v-isolation by brute force over sub-multisets of W.
If v-isolated: build W*, v*, compare [W*,v*] with [W,v] (bijection of elements and of covers via
blockwise substitution L).  If not v-isolated: record whether the recoded interval happens to
have the same size (negative control).
"""
import itertools
import random
import sys
from collections import Counter
from eng import *
from chk_C import rand_partition


def proj(w, core):
    return tuple(w[i] for i in core)


def v_isolated(W, v, c, core):
    cnt = Counter(W)
    keys = list(cnt)
    table = {}
    for counts in itertools.product(*[range(cnt[k] + 1) for k in keys]):
        s = [0] * len(W[0])
        nc = 0
        for k, n in zip(keys, counts):
            if n:
                for j in range(len(s)):
                    s[j] += n * k[j]
                if proj(k, core) == c:
                    nc += n
        s = tuple(s)
        if not any(leqv(s, b) for b in v):
            continue
        table.setdefault(s, set()).add(nc)
    return all(len(x) == 1 for x in table.values())


def recode(W, v, c, core):
    k = len(W[0])

    def star(w):
        if proj(w, core) == c:
            w = list(w)
            for t, i in enumerate(core):
                w[i] -= c[t]
            return tuple(w) + (1,)
        return tuple(w) + (0,)

    Ws = [star(w) for w in W]
    g = grouping(list(W), list(v))
    vs = [tuple([0] * (k + 1)) for _ in v]
    for i, j in enumerate(g):
        vs[j] = add(vs[j], Ws[i])
    return canon(Ws), canon(vs)


def Lmap(z, c, core, k):
    out = []
    for w in z:
        w = list(w)
        gam = w.pop()
        for t, i in enumerate(core):
            w[i] += gam * c[t]
        out.append(tuple(w))
    return canon(out)


def compare(W, v, c, core):
    k = len(W[0])
    e1, c1 = interval(W, v)
    Ws, vs = recode(W, v, c, core)
    e2, c2 = interval(Ws, vs)
    img = {z: Lmap(z, c, core, k) for z in e2}
    S1 = set(e1)
    if len(set(img.values())) != len(e2) or set(img.values()) != S1:
        return False, len(e1), len(e2)
    cov1 = sum(len(x) for x in c1.values())
    cov2 = sum(len(x) for x in c2.values())
    if cov1 != cov2:
        return False, len(e1), len(e2)
    for z in e2:
        for y in c2[z]:
            if img[y] not in c1[img[z]]:
                return False, len(e1), len(e2)
    return True, len(e1), len(e2)


def run_pair(W, v, core, st):
    vals = {proj(w, core) for w in W if any(proj(w, core))}
    for c in vals:
        iso = v_isolated(W, v, c, core)
        if iso:
            ok, a, b = compare(W, v, c, core)
            st['iso_n'] = st.get('iso_n', 0) + 1
            if sum(c) >= 2:
                st['iso_mass2'] = st.get('iso_mass2', 0) + 1
            if not ok:
                st['iso_FAIL'] = st.get('iso_FAIL', 0) + 1
                print('FAIL', W, v, c, a, b)
        else:
            ok, a, b = compare(W, v, c, core)
            st['noniso_n'] = st.get('noniso_n', 0) + 1
            if not ok:
                st['noniso_breaks'] = st.get('noniso_breaks', 0) + 1


if __name__ == '__main__':
    mode = sys.argv[1]
    lam = eval(sys.argv[2])
    core = [i for i, x in enumerate(lam) if x >= 3]
    st = {}
    if mode == 'exh':
        for v in all_partitions(lam):
            elems, _ = down_set(v)
            for W in elems:
                run_pair(W, v, core, st)
    else:
        rng = random.Random(int(sys.argv[4]))
        N = int(sys.argv[3])
        done = 0
        while done < N:
            v = rand_partition(lam, rng)
            # random refinement
            W = []
            for b in v:
                us = []
                for i, cnt in enumerate(b):
                    us += [tuple(1 if j == i else 0 for j in range(len(lam)))] * cnt
                rng.shuffle(us)
                nb = rng.randint(1, len(us))
                bl = [None] * nb
                for i, u in enumerate(us):
                    j = rng.randrange(nb) if i >= nb else i
                    bl[j] = u if bl[j] is None else add(bl[j], u)
                W += bl
            W = canon(W)
            if len(W) - len(v) > 10:
                continue
            run_pair(W, v, core, st)
            done += 1
    print(lam, mode, st)
