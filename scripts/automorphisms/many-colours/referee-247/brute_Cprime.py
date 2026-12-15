# (C') の直接検査: 質量 N の全形の全ての単元でない余原子(色の同一視なし)で、
# max D >= 4 か、rank vector が質量 N-1 の全ての V_nu と異なるか
import sys, time
from core import *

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



t0 = time.time()
for N in [int(x) for x in sys.argv[1:]]:
    rvV = {nu: rank_vector(build_V(nu)[0]) for nu in shapes(N - 1)}
    tot = 0; byD = 0; byRV = 0; fail = []
    for lam in shapes(N):
        els = build_V(lam)[0]
        for c in els:
            if len(c) != 2:
                continue
            al, be = c
            if sum(al) < 2 or sum(be) < 2:
                continue
            tot += 1
            if max(D_fast(al, be).values()) >= 4:
                byD += 1; continue
            rv = rank_vector(build_interval(al, be)[0])
            if rv in rvV.values():
                fail.append((lam, c))
            else:
                byRV += 1
    print("N=%d non-singleton coatoms %d: by D %d, by rank vector %d, UNRESOLVED %s  (%.0fs)" % (N, tot, byD, byRV, fail, time.time() - t0), flush=True)
