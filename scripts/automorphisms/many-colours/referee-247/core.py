# REQ-247 独立再計算の共通部分(標準ライブラリのみ、著者のコードは読んでいない)
import itertools
from functools import lru_cache


def subvecs(v):
    """0 < u <= v の全ての u"""
    out = []
    for u in itertools.product(*[range(x + 1) for x in v]):
        if any(u):
            out.append(u)
    return out


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


@lru_cache(maxsize=None)
def vparts(v, maxpart=None):
    """v のベクトル分割(多重集合、ブロックは降順タプル)"""
    if not any(v):
        return [()]
    res = []
    for u in subvecs(v):
        if maxpart is not None and u > maxpart:
            continue
        for rest in vparts(sub(v, u), u):
            res.append((u,) + rest)
    return res


def norm(blocks):
    return tuple(sorted(blocks, reverse=True))


def build_V(lam):
    """V_lam: 元(正規形)のリストと上被覆の辞書"""
    lam = tuple(lam)
    els = [norm(p) for p in vparts(lam)]
    els = sorted(set(els))
    return els, upcovers_fn(els)


def merges(p):
    """p の 2 ブロック併合で得られる元の集合"""
    out = set()
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            q = list(p[:i]) + list(p[i + 1:j]) + list(p[j + 1:]) + [add(p[i], p[j])]
            out.add(norm(q))
    return out


def upcovers_fn(els):
    S = set(els)
    return {p: {q for q in merges(p) if q in S} for p in els}


def leq_c(p, alpha, beta):
    """p <= {alpha, beta} : p の部分多重集合で和が alpha、残りが beta"""
    k = len(alpha)
    n = len(p)
    tot = tuple(sum(b[i] for b in p) for i in range(k))
    if tot != add(alpha, beta):
        return False
    # 部分集合和(ブロック数は小さい)
    for r in range(1, n):
        for idx in itertools.combinations(range(n), r):
            s = [0] * k
            for i in idx:
                for t in range(k):
                    s[t] += p[i][t]
            if tuple(s) == tuple(alpha):
                return True
    return False


def build_interval(alpha, beta):
    """[0^, {alpha,beta}] を明示的に: alpha の分割と beta の分割の和集合"""
    els = set()
    for pa in vparts(tuple(alpha)):
        for pb in vparts(tuple(beta)):
            els.add(norm(pa + pb))
    els = sorted(els)
    return els, upcovers_fn(els)


def D_generic(els, up):
    """一般の有限 graded 半順序(最大元 1 つ)での D: 各余原子 c について
    w < c、余階数 2、P の中の上被覆がちょうど 2 個の w の数。
    余階数はブロック数で: 最大元のブロック数 + 1/+2。上被覆は up(P の中)。"""
    top = min(els, key=len)
    b0 = len(top)
    down = {p: set() for p in els}
    for p in els:
        for q in up[p]:
            down[q].add(p)
    coatoms = [p for p in els if top in up[p]]
    assert all(len(c) == b0 + 1 for c in coatoms)
    res = {}
    for c in coatoms:
        # 余階数 2 の元で c 未満 = c に被覆される元(graded)
        ws = down[c]
        res[c] = sum(1 for w in ws if len(up[w]) == 2)
    return res


def rank_vector(els):
    from collections import Counter
    C = Counter(len(p) for p in els)
    return tuple(C[b] for b in sorted(C, reverse=True))


def shapes(N):
    """質量 N の形(整数の分割、降順)"""
    def gen(n, m):
        if n == 0:
            yield ()
            return
        for k in range(min(n, m), 0, -1):
            for r in gen(n - k, k):
                yield (k,) + r
    return list(gen(N, N))


def s_of(v):
    P = 1
    for x in v:
        P *= x + 1
    e = 1 if all(x % 2 == 0 for x in v) else 0
    return (P - 2 + e) // 2
