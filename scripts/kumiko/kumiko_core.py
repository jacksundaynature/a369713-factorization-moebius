"""組香の数え上げの基本道具(全数列挙と公式)。

記法
- 包の位置 [n] = {0..n-1}(焚く順)。真の配置 = 語 w: [n] -> 種類。
- 用意した包の型 m = (m_1..m_k)(種類 i の包数)。
- 抜き取り: 用意した N=sum m 包から無作為に n 包を焚く(順序も無作為)。
- 答え: 試香のある種類 L は名で、ない種類 U は「同異」だけで答える。
  答え = 語 w を U の名の付け替えで割った類。
"""
from fractions import Fraction
from itertools import product, permutations
from math import factorial, comb
from collections import Counter
import functools


def set_partitions(elems):
    elems = list(elems)
    if not elems:
        yield []
        return
    first, rest = elems[0], elems[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def canon_partition(p):
    return tuple(sorted(tuple(sorted(b)) for b in p))


def kernel(w):
    d = {}
    for i, c in enumerate(w):
        d.setdefault(c, []).append(i)
    return canon_partition(d.values())


def answer_class(w, U):
    """名の分かる香はそのまま、名の分からない香(U)は出現順に正規化した記号に置き換える。"""
    ren = {}
    out = []
    for c in w:
        if c in U:
            if c not in ren:
                ren[c] = ('?', len(ren))
            out.append(ren[c])
        else:
            out.append(c)
    return tuple(out)


def falling(a, b):
    r = 1
    for t in range(b):
        r *= a - t
    return r


def word_prob(w, m):
    """用意 m から n=len(w) 包を無作為の順に焚いたとき語 w が出る確率。"""
    n = len(w)
    N = sum(m)
    cnt = Counter(w)
    num = 1
    for c, a in cnt.items():
        num *= falling(m[c], a)
    return Fraction(num, falling(N, n))


def possible_words(m, n):
    k = len(m)
    for w in product(range(k), repeat=n):
        cnt = Counter(w)
        if all(cnt[i] <= m[i] for i in range(k)):
            yield w


def answer_distribution(m, n, L):
    """真の答え(類)の確率分布。L: 試香のある種類の集合。"""
    U = set(range(len(m))) - set(L)
    dist = Counter()
    for w in possible_words(m, n):
        dist[answer_class(w, U)] += word_prob(w, m)
    return dist


# ---------- 公式(指数型母関数) ----------

def poly_mul(a, b, n):
    c = [Fraction(0)] * (n + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if i + j > n:
                break
            c[i + j] += x * y
    return c


def trunc_exp(cap, n):
    return [Fraction(1, factorial(j)) if j <= cap else Fraction(0) for j in range(n + 1)]


def count_feasible_answers_formula(m, n, L):
    """起こりうる答えの数 = n! [x^n] prod_{i in L} e_{m_i}(x) * F_U(x)。
    F_U: 名の分からない種類の容量 c_U に、ブロックを単射で入れられる集合分割の EGF。
    F_U は容量の多重集合ごとに、ブロック大きさの多重集合が入るかを判定して作る。"""
    U = [i for i in range(len(m)) if i not in set(L)]
    caps = sorted((m[i] for i in U), reverse=True)
    # F_U の係数: 位置 j 個の集合分割のうち、ブロックの大きさが caps に単射で入るものの数 / j!
    FU = [Fraction(0)] * (n + 1)
    for j in range(n + 1):
        FU[j] = Fraction(count_partitions_fitting(j, tuple(caps)), factorial(j))
    poly = FU
    for i in L:
        poly = poly_mul(poly, trunc_exp(m[i], n), n)
    return poly[n] * factorial(n)


def int_partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in int_partitions(n - p, p):
            yield (p,) + rest


def fits(lam, caps):
    """大きさ lam(降順)のブロックを容量 caps(降順)へ単射で入れられるか。降順どうしの照合で判定(Hall)。"""
    if len(lam) > len(caps):
        return False
    return all(lam[i] <= caps[i] for i in range(len(lam)))


def n_set_partitions_of_type(lam):
    n = sum(lam)
    d = 1
    for p in lam:
        d *= factorial(p)
    for v in Counter(lam).values():
        d *= factorial(v)
    return factorial(n) // d


def count_partitions_fitting(j, caps):
    return sum(n_set_partitions_of_type(lam) for lam in int_partitions(j) if fits(lam, caps))
