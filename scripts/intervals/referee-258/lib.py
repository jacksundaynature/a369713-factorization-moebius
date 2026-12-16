# 査読用の独立実装(ANS-257 の著者コードは使わない)。標準ライブラリのみ。
from functools import lru_cache
from itertools import product
from collections import Counter

def vadd(u, v): return tuple(a + b for a, b in zip(u, v))
def vsub(u, v): return tuple(a - b for a, b in zip(u, v))
def vle(u, v): return all(a <= b for a, b in zip(u, v))
def mass(u): return sum(u)

def partitions_int(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield (); return
    for k in range(min(n, mx), 0, -1):
        for r in partitions_int(n - k, k): yield (k,) + r

def subvecs(v):
    """全ての非零の部分ベクトル"""
    for t in product(*[range(a + 1) for a in v]):
        if any(t): yield t

@lru_cache(maxsize=None)
def mset_partitions(v, mx=None):
    """ベクトル v の多重集合分割(ブロックの非増加列, 辞書順)を全て返す。"""
    if not any(v): return [()]
    res = []
    for b in subvecs(v):
        if mx is not None and b > mx: continue
        for rest in mset_partitions(vsub(v, b), b):
            res.append((b,) + rest)
    return res

def V(shape):
    return mset_partitions(tuple(shape))

def refines(z, y):
    """z ≤ y: z のブロックを y のブロックに割り当て、和が一致するか(バックトラック)。"""
    z = sorted(z, key=lambda b: (-mass(b), b))
    rem = [list(b) for b in y]
    if sum(map(mass, z)) != sum(map(mass, y)): return False
    def go(i):
        if i == len(z):
            return all(not any(r) for r in rem)
        b = z[i]; seen = set()
        for j, r in enumerate(rem):
            t = tuple(r)
            if t in seen: continue
            if all(x <= y_ for x, y_ in zip(b, r)):
                seen.add(t)
                for k in range(len(b)): r[k] -= b[k]
                ok = go(i + 1)
                for k in range(len(b)): r[k] += b[k]
                if ok: return True
        return False
    return go(0)

def canon(z): return tuple(sorted(z, reverse=True))

def leq_matrix(elems):
    n = len(elems)
    return [[refines(elems[i], elems[j]) for j in range(n)] for i in range(n)]

# ---- 半順序の同型判定(バックトラック) ----
def poset_iso(A, LA, B, LB):
    """A, B: 元のリスト, LA, LB: ≤ の行列。同型なら True。"""
    n = len(A)
    if n != len(B): return False
    def inv(L):
        n = len(L)
        down = [sum(L[j][i] for j in range(n)) for i in range(n)]
        up = [sum(L[i][j] for j in range(n)) for i in range(n)]
        base = [(down[i], up[i]) for i in range(n)]
        # 1 回の精密化
        sig = []
        for i in range(n):
            d = tuple(sorted(base[j] for j in range(n) if L[j][i] and j != i))
            u = tuple(sorted(base[j] for j in range(n) if L[i][j] and j != i))
            sig.append((base[i], d, u))
        return sig
    sa, sb = inv(LA), inv(LB)
    if sorted(sa) != sorted(sb): return False
    order = sorted(range(n), key=lambda i: sum(1 for j in range(n) if sa[j] == sa[i]))
    m = [-1] * n; used = [False] * n
    def go(k):
        if k == n: return True
        i = order[k]
        for j in range(n):
            if used[j] or sb[j] != sa[i]: continue
            ok = True
            for kk in range(k):
                i2 = order[kk]; j2 = m[i2]
                if LA[i][i2] != LB[j][j2] or LA[i2][i] != LB[j2][j]:
                    ok = False; break
            if ok:
                m[i] = j; used[j] = True
                if go(k + 1): return True
                m[i] = -1; used[j] = False
        return False
    return go(0)

def lower_interval(x):
    """[0̂,x] を ∏V_{B_i} の ⊎ の像として"""
    parts = [mset_partitions(b) for b in x]
    return sorted({canon(sum(t, ())) for t in product(*parts)})

def interval_from(shape_elems, lo, hi):
    return [z for z in shape_elems if refines(lo, z) and refines(z, hi)]
