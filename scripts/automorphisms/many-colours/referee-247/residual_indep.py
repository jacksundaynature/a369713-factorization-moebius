# (4) 残る有限個の独立な列挙(22 個の手書きリストを使わず、P(v) <= 14 の全ベクトルから)
import itertools, time
from collections import Counter, defaultdict
from core import *

t0 = time.time()


def P(v):
    r = 1
    for x in v:
        r *= x + 1
    return r


def D_fast(al, be):
    """[0^, {al,be}] の余原子ごとの D(区間の中の上被覆で数える)"""
    k = len(al)
    coat = set()
    for A, B in [(al, be), (be, al)]:
        for u in subvecs(A):
            w = sub(A, u)
            if any(w):
                coat.add(norm([u, w, B]))
    res = {}
    for a in coat:
        ws = set()
        for i, blk in enumerate(a):
            rest = a[:i] + a[i + 1:]
            for u in subvecs(blk):
                w = sub(blk, u)
                if any(w):
                    ws.add(norm(list(rest) + [u, w]))
        cnt = 0
        for w in ws:
            ups = {q for q in merges(w) if leq_c(q, al, be)}
            if len(ups) == 2:
                cnt += 1
        res[a] = cnt
    return res


# 検証: D_fast と D_generic の一致(小さい場合)
for al, be in [((3, 1), (2, 1)), ((2, 2), (2, 2)), ((4, 0), (0, 3)), ((2, 1, 0), (0, 1, 2)), ((3, 0), (3, 0))]:
    Iels, Iup = build_interval(al, be)
    assert D_fast(al, be) == D_generic(Iels, Iup), (al, be)
print("D_fast == D_generic on samples")

# P <= 14 のベクトル(台の大きさ <= 3)
small = []  # 台を (値の多重集合) で保持
for supp in range(1, 4):
    for vals in itertools.product(range(1, 14), repeat=supp):
        if list(vals) != sorted(vals, reverse=True):
            continue
        if P(vals) <= 14:
            small.append(vals)
print("vectors with P<=14 up to colour perm:", len(small), sorted(small))

cases = set()
for k in range(1, 7):
    perms = list(itertools.permutations(range(k)))
    for va in small:
        for vb in small:
            if len(va) > k or len(vb) > k or len(va) + len(vb) < k:
                continue
            # va を色 0..|va|-1 に置き、vb の値を k 色に単射で配置
            al = tuple(list(va) + [0] * (k - len(va)))
            for pos in itertools.permutations(range(k), len(vb)):
                be = [0] * k
                for p_, x in zip(pos, vb):
                    be[p_] = x
                be = tuple(be)
                lam = add(al, be)
                if 0 in lam:
                    continue
                best = None
                for pm in perms:
                    a2 = tuple(al[pm[i]] for i in range(k)); b2 = tuple(be[pm[i]] for i in range(k))
                    key = tuple(sorted([a2, b2]))
                    if best is None or key < best:
                        best = key
                cases.add(best)
print("all pairs with both P<=14 (colour-perm classes):", len(cases))

resid = []
for al, be in cases:
    if sum(al) < 2 or sum(be) < 2:
        continue
    if al != be:
        if max(s_of(al), s_of(be)) >= 7:
            continue
    else:
        if s_of(al) >= 5:
            continue
    resid.append((al, be))
print("residual (not covered by Thm D, both |.|>=2), all colour counts:", len(resid))
print("  of which >=2 colours:", sum(1 for a, b in resid if len(a) >= 2))
print("  max N:", max(sum(a) + sum(b) for a, b in resid))

surv = []
for al, be in sorted(resid, key=lambda x: (sum(x[0]) + sum(x[1]), x)):
    if len(al) < 2:
        continue
    D = D_fast(al, be)
    if max(D.values()) <= 3:
        surv.append((al, be))
byN = Counter(sum(a) + sum(b) for a, b in surv)
print("survivors (max D<=3, >=2 colours):", len(surv), dict(sorted(byN.items())), round(time.time() - t0, 1), flush=True)

# 生き残り(N>=7)の rank vector を全ての V_nu(|nu|=N-1)と比べる
rvV = {}
bad = []
for al, be in surv:
    N = sum(al) + sum(be)
    if N < 7:
        continue
    if N - 1 not in rvV:
        rvV[N - 1] = {nu: rank_vector(build_V(nu)[0]) for nu in shapes(N - 1)}
    Iels, _ = build_interval(al, be)
    rv = rank_vector(Iels)
    hit = [nu for nu, r in rvV[N - 1].items() if r == rv]
    print("  N=%d %s %s rank vector %s match: %s" % (N, al, be, rv, hit))
    if hit:
        bad.append((al, be, hit))
print("N>=7 survivors:", sum(1 for a, b in surv if sum(a) + sum(b) >= 7), "rank-vector collisions:", bad)
print("time", round(time.time() - t0, 1))
