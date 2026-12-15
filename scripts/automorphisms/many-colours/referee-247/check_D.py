# (1)(2)(3)(6) の検算: D の定義どおりの計算、補題 1、補題 2、陽性対照
import sys, time
from collections import Counter
from core import *

MAXN = int(sys.argv[1]) if len(sys.argv) > 1 else 8
t0 = time.time()

# s の式
for v in [(2,), (3,), (4,), (13,), (1, 1), (2, 2), (3, 2), (2, 1, 1), (4, 4), (6, 0, 2)]:
    vv = tuple(x for x in v)
    direct = len({tuple(sorted([u, sub(vv, u)])) for u in subvecs(vv) if any(sub(vv, u))})
    assert direct == s_of(vv), (v, direct, s_of(vv))
print("s formula ok")

# 補題 1: V_nu の max D(|nu| <= MAXN+1)と、上被覆 2 個の 3 ブロック元の総数(参考)
maxDV = {}
for M in range(3, MAXN + 2):
    for nu in shapes(M):
        els, up = build_V(nu)
        D = D_generic(els, up)
        maxDV[nu] = max(D.values()) if D else None
        tot2 = sum(1 for p in els if len(p) == 3 and len(up[p]) == 2)
        if nu in [(4, 4), (6,), (2, 2, 2)]:
            print("example nu", nu, "D per coatom", sorted(D.values(), reverse=True), "all 3-block w with 2 covers:", tot2)
    print("mass", M, "max D over V_nu:", max(v for v in maxDV.values() if v is not None), flush=True)
allmax = max(v for v in maxDV.values() if v is not None)
print("Lemma1: max D over all V_nu, |nu| <=", MAXN + 1, "=", allmax)

# 区間: 質量 <= MAXN の全形の全余原子
viol2 = 0; nint = 0; mismatch_sub = 0; ctrl_bad = 0; ctrl = 0
nonsing_maxD_le3 = []
for N in range(3, MAXN + 1):
    for lam in shapes(N):
        els, up = build_V(lam)
        top = (tuple(lam),)
        coat = [p for p in els if len(p) == 2]
        k = len(lam)
        for c in coat:
            al, be = c
            Iels, Iup = build_interval(al, be)
            # 明示区間が V_lam の下側集合と一致するか(下から辿って確認)
            S = set(); stack = [c]
            down = {}
            if N <= 7:
                for p in els:
                    if leq_c(p, al, be):
                        S.add(p)
                if S != set(Iels):
                    mismatch_sub += 1
            D = D_generic(Iels, Iup)
            nint += 1
            single = (sum(al) == 1) or (sum(be) == 1)
            if single:
                e, rest = (al, be) if sum(al) == 1 else (be, al)
                mu = tuple(sorted([x for x in rest if x > 0], reverse=True))
                Vels, Vup = build_V(mu) if mu else ([()], {(): set()})
                ctrl += 1
                if len(Vels) > 2:
                    DV = D_generic(Vels, Vup)
                    if sorted(D.values()) != sorted(DV.values()) or rank_vector(Iels) != rank_vector(Vels):
                        ctrl_bad += 1
                continue
            mD = max(D.values())
            # 補題 2 の下界
            if al != be:
                for A, B in [(al, be), (be, al)]:
                    # 適格な a = {A1, A2, B}(A の 2 分割でどちらも B と異なる)
                    for u in subvecs(A):
                        w = sub(A, u)
                        if not any(w) or u < w:
                            continue
                        if u == B or w == B:
                            continue
                        a = norm([u, w, B])
                        if D[a] < s_of(B) - 3:
                            viol2 += 1
            else:
                for u in subvecs(al):
                    w = sub(al, u)
                    if not any(w) or u < w:
                        continue
                    a = norm([u, w, al])
                    if D[a] < s_of(al) - 1:
                        viol2 += 1
            if mD <= 3 and N >= 7 and sum(1 for x in lam if x) >= 2:
                nonsing_maxD_le3.append((lam, c))
    print("N", N, "done", round(time.time() - t0, 1), flush=True)

print("intervals:", nint, "explicit-interval != downset(N<=7):", mismatch_sub)
print("Lemma2 violations:", viol2)
print("singleton controls:", ctrl, "bad:", ctrl_bad)
print("non-singleton coatoms with max D<=3, N>=7, >=2 colours (no colour identification):", len(nonsing_maxD_le3))
for x in nonsing_maxD_le3:
    print("  ", x)
print("time", round(time.time() - t0, 1))
