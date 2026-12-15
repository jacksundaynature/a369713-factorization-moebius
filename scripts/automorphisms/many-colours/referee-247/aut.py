# (6) 定理 E を質量 6・7 の全形で直接: |Aut(V_lam)| と |G_lam の像| の比較
# 方法: 色の精密化 + 安定化部分群の鎖(各段で軌道を「その写像を延長する自己同型が存在するか」の探索で求める)
import sys, time, itertools
from math import factorial
from collections import Counter
from core import *

sys.setrecursionlimit(10000)


def prepare(lam):
    els, up = build_V(lam)
    idx = {p: i for i, p in enumerate(els)}
    n = len(els)
    U = [[idx[q] for q in up[p]] for p in els]
    Dn = [[] for _ in range(n)]
    for i in range(n):
        for j in U[i]:
            Dn[j].append(i)
    rk = [len(p) for p in els]
    return els, idx, U, Dn, rk


def refine(n2, U, Dn, col):
    """2 つの複製を並べた 2n 頂点で、等しい色の扱いを共通にした精密化"""
    ncls = len(set(col))
    while True:
        sig = [(col[i], tuple(sorted(col[j] for j in U[i])), tuple(sorted(col[j] for j in Dn[i]))) for i in range(n2)]
        keys = {s: t for t, s in enumerate(sorted(set(sig)))}
        new = [keys[s] for s in sig]
        m = len(keys)
        col = new
        if m == ncls:
            return col
        ncls = m


class Searcher:
    def __init__(self, lam):
        self.els, self.idx, U, Dn, rk = prepare(lam)
        n = self.n = len(self.els)
        self.U2 = U + [[j + n for j in l] for l in U]
        self.D2 = Dn + [[j + n for j in l] for l in Dn]
        self.base = rk + rk
        self.U = U
        self.calls = 0

    def colour(self, pairs):
        n = self.n
        col = list(self.base)
        for t, (v, u) in enumerate(pairs):
            col[v] = 1000 + t
            col[u + n] = 1000 + t
        return refine(2 * n, self.U2, self.D2, col)

    def exists(self, pairs):
        self.calls += 1
        n = self.n
        col = self.colour(pairs)
        L = Counter(col[:n]); R = Counter(col[n:])
        if L != R:
            return False
        if all(c == 1 for c in L.values()):
            pos = {col[n + i]: i for i in range(n)}
            f = [pos[col[i]] for i in range(n)]
            for i in range(n):
                if sorted(f[j] for j in self.U[i]) != sorted(self.U[f[i]]):
                    return False
            return True
        # 最小の非自明な色クラス
        cls = min((c for c, m in L.items() if m > 1), key=lambda c: (L[c], c))
        v = next(i for i in range(n) if col[i] == cls)
        for u in range(n):
            if col[n + u] == cls:
                if self.exists(pairs + [(v, u)]):
                    return True
        return False

    def order(self):
        n = self.n
        pairs = []
        total = 1
        while True:
            col = self.colour(pairs)
            L = Counter(col[:n])
            if all(c == 1 for c in L.values()):
                break
            cls = min((c for c, m in L.items() if m > 1), key=lambda c: (L[c], c))
            cand = [i for i in range(n) if col[i] == cls]
            v = cand[0]
            orb = sum(1 for u in cand if u == v or self.exists(pairs + [(v, u)]))
            total *= orb
            pairs = pairs + [(v, v)]
        return total


def G_image(lam):
    els = build_V(lam)[0]
    S = set(els)
    k = len(lam)
    maps = set()
    for pm in itertools.permutations(range(k)):
        if any(lam[pm[i]] != lam[i] for i in range(k)):
            continue
        img = tuple(norm([tuple(b[pm[i]] for i in range(k)) for b in p]) for p in els)
        maps.add(img)
    return len(maps)


if __name__ == "__main__":
    masses = [int(x) for x in sys.argv[1:]] or [6, 7]
    for N in masses:
        for lam in shapes(N):
            t = time.time()
            S = Searcher(lam)
            a = S.order()
            g = G_image(lam)
            print(N, lam, "|V|=%d" % S.n, "|Aut|=%d" % a, "|G image|=%d" % g, "OK" if a == g else "DIFF", "%.1fs" % (time.time() - t), flush=True)
