"""V_lambda: multiset partitions of {1^l1, 2^l2, ...} under refinement.
Implementation A (direct on multisets of block vectors).

An element is a sorted tuple of block codes; a block (c_1..c_d) with c_i <= l_i is
encoded as sum c_i * B^i with B = max(l)+1, so adding codes = adding vectors (no carry).
  C(x)      : number of maximal (saturated) chains x -> top, via distinct covers.
  strict(x) : list b with b[i] = number of strict chains x=y0<y1<...<yi=top.
  Z(m)      = sum_i b_i * binom(m, i)  (multichains 0=x0<=...<=xm=1).
"""
import sys
from functools import lru_cache
from math import comb
from fractions import Fraction

sys.setrecursionlimit(10000)


class Shape:
    def __init__(self, lam):
        self.lam = tuple(lam)
        self.B = max(lam) + 1
        units = []
        for i, l in enumerate(lam):
            units += [self.B ** i] * l
        self.bottom = tuple(sorted(units))
        self.top_code = sum(l * self.B ** i for i, l in enumerate(lam))
        self.top = (self.top_code,)
        self.mass = sum(lam)
        self.rank = self.mass - 1
        self._C = {self.top: 1}
        self._S = {self.top: (1,)}
        self._coarse = {}

    # ---- covers: merge two blocks -------------------------------------------------
    def covers(self, x):
        out = set()
        k = len(x)
        seen = set()
        for i in range(k):
            for j in range(i + 1, k):
                p = (x[i], x[j])
                if p in seen:
                    continue
                seen.add(p)
                rest = list(x[:i] + x[i + 1:j] + x[j + 1:])
                rest.append(x[i] + x[j])
                out.add(tuple(sorted(rest)))
        return out

    def C(self, x):
        r = self._C.get(x)
        if r is None:
            r = sum(self.C(y) for y in self.covers(x))
            self._C[x] = r
        return r

    # ---- all coarsenings (distinct elements y >= x) -------------------------------
    def coarsenings(self, ms):
        """ms: sorted tuple of codes. returns frozenset of sorted tuples of sums."""
        r = self._coarse.get(ms)
        if r is not None:
            return r
        if not ms:
            return frozenset([()])
        first, rest = ms[0], ms[1:]
        # distinct values with multiplicity in rest
        vals = []
        cnts = []
        for v in rest:
            if vals and vals[-1] == v:
                cnts[-1] += 1
            else:
                vals.append(v)
                cnts.append(1)
        res = set()
        # choose sub-multiset S of rest (counts s_t <= cnts[t]) to join with first
        def rec(t, chosen_sum, remaining):
            if t == len(vals):
                rem = tuple(remaining)
                for tail in self.coarsenings(rem):
                    res.add(tuple(sorted(tail + (first + chosen_sum,))))
                return
            v, c = vals[t], cnts[t]
            for s in range(c + 1):
                rec(t + 1, chosen_sum + s * v, remaining + [v] * (c - s))
        rec(0, 0, [])
        fr = frozenset(res)
        self._coarse[ms] = fr
        return fr

    def strict(self, x):
        r = self._S.get(x)
        if r is not None:
            return r
        acc = [0] * (self.rank + 2)
        for y in self.coarsenings(x):
            if y == x:
                continue
            b = self.strict(y)
            for i, v in enumerate(b):
                acc[i + 1] += v
        while acc and acc[-1] == 0:
            acc.pop()
        r = tuple(acc)
        self._S[x] = r
        return r

    def chain_counts(self):
        return self.strict(self.bottom)

    def n_elements(self):
        return len(self.coarsenings(self.bottom))


def zeta_values(b, ms):
    return [sum(bi * comb(m, i) for i, bi in enumerate(b)) for m in ms]


def zeta_poly(b):
    """coefficients (Fractions) of Z(m) = sum_i b_i binom(m,i) in powers of m."""
    deg = len(b) - 1
    coeffs = [Fraction(0)] * (deg + 1)
    for i, bi in enumerate(b):
        # binom(m,i) = m(m-1)...(m-i+1)/i!
        p = [Fraction(1)]
        for j in range(i):
            # multiply p by (m - j)
            q = [Fraction(0)] * (len(p) + 1)
            for k, c in enumerate(p):
                q[k + 1] += c
                q[k] -= j * c
            p = q
        f = 1
        for j in range(2, i + 1):
            f *= j
        for k, c in enumerate(p):
            coeffs[k] += bi * c / f
    return coeffs


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


if __name__ == "__main__":
    lam = tuple(int(t) for t in sys.argv[1].split(","))
    S = Shape(lam)
    print(lam, "C=", S.C(S.bottom))
