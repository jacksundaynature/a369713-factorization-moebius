"""check_lemmas: numerical sanity checks of the proved lemmas of Sections 2-4.
None of these is a premise; all statements checked here are proved in the paper.

  (1) Lemma 3.1 (U): for every shape of mass 2..7 and every colour i, the map
      sigma -> sigma + {e_i} is a bijection from V_{lambda-e_i} onto the lower
      interval of c_i = {lambda - e_i, e_i} that preserves and reflects covers;
      for mass >= 3 the singleton coatoms of distinct colours are distinct.
  (2) Lemma 3.2 (T): for every shape of mass <= 8, distinct elements without
      singleton blocks having the same rank have different sets L(pi).
  (3) Lemma 4.3 (recovery): for every shape of mass <= 30 with d >= 2, lambda
      is recovered from d and the multiset of shapes of lambda - e_i by the
      recursion m_v = (T_v - m_{v+1}) / (d - 1).
  (4) Proposition 2.3: for every shape of mass 3..8 the generators of the
      colour group act on the singleton coatoms as the corresponding colour
      transpositions (so the action is faithful); for (1,1) the swap of the
      two colours is the identity of V_(1,1).
"""
from collections import Counter
from common import (shapes, build, down_set, unit, sub, mparts, merges,
                    singleton_coatom_indices, colour_generators, emit)

ok = True
out = {}

# (1)
good = True
cnt = 0
for N in range(2, 8):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        d = len(lam)
        cs = []
        for i in range(d):
            e = unit(d, i)
            mu = sub(lam, e)
            c = idx[tuple(sorted((e, mu)))]
            cs.append(c)
            S = down_set(dn, c)
            src = [tuple(sorted(p)) for p in mparts(mu)]
            img = [idx[tuple(sorted(p + (e,)))] for p in src]
            good &= len(set(img)) == len(src) and set(img) == S
            pos = {p: k for k, p in enumerate(src)}
            for p in src:
                ups_src = {pos[q] for q in merges(p)}
                ups_img = {img.index(y) for y in up[img[pos[p]]] if y in S}
                good &= ups_src == ups_img
            cnt += 1
        if N >= 3:
            good &= len(set(cs)) == d
ok &= good
out["(1)_lemma_U"] = {"cases": cnt, "ok": good}

# (2)
good = True
nF = 0
for N in range(2, 9):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        W = [any(sum(b) == 1 for b in e) for e in el]
        seen = {}
        for x in range(len(el)):
            if W[x]:
                continue
            nF += 1
            L = frozenset(y for y in down_set(dn, x) if W[y])
            key = (rk[x], L)
            good &= key not in seen
            seen[key] = x
ok &= good
out["(2)_lemma_T"] = {"singleton_free_elements": nF, "ok": good}

# (3)
good = True
n3 = 0
for N in range(2, 31):
    for lam in shapes(N):
        d = len(lam)
        if d < 2:
            continue
        dels = []
        for i in range(d):
            mu = list(lam)
            mu[i] -= 1
            dels.append(tuple(sorted((x for x in mu if x), reverse=True)))
        T = Counter()
        for mu in dels:
            T.update(mu)
        m = {}
        top = max(T) if T else 0
        for v in range(top + 1, 0, -1):
            num = T.get(v, 0) - m.get(v + 1, 0)
            good &= num % (d - 1) == 0
            m[v] = num // (d - 1)
        rec = tuple(sorted((v for v, k in m.items() for _ in range(k)), reverse=True))
        good &= rec == lam
        n3 += 1
ok &= good
out["(3)_recovery"] = {"shapes": n3, "ok": good}

# (4)
good = True
for N in range(3, 9):
    for lam in shapes(N):
        el, idx, up, dn, rk = build(lam)
        cs = singleton_coatom_indices(lam, idx)
        for (i, j), p in colour_generators(lam, el, idx):
            good &= p[cs[i]] == cs[j] != cs[i]
el, idx, up, dn, rk = build((1, 1))
(_, p), = colour_generators((1, 1), el, idx)
good &= p == tuple(range(len(el)))
ok &= good
out["(4)_faithfulness"] = good
emit("lemmas", ok, out)
