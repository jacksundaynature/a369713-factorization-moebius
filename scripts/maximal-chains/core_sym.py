"""Implementation A' : as core.py, but memo keys are normalised under colour
permutations that preserve lambda (poset automorphisms of V_lambda), and the
coarsening enumeration memo is local to one call (memory)."""
import sys
from core import Shape as _S

class ShapeSym(_S):
    def __init__(self, lam):
        super().__init__(lam)
        B = self.B; d = len(lam)
        self.d = d
        groups = {}
        for i, l in enumerate(lam):
            groups.setdefault(l, []).append(i)
        self.groups = [g for g in groups.values() if len(g) > 1]
        self.pw = [B ** i for i in range(d)]

    def decode(self, c):
        B = self.B; v = []
        for _ in range(self.d):
            v.append(c % B); c //= B
        return v

    def norm(self, x):
        if not self.groups:
            return x
        rows = [self.decode(c) for c in x]
        for _ in range(4):
            rows.sort()
            changed = False
            for g in self.groups:
                cols = [tuple(r[i] for r in rows) for i in g]
                order = sorted(range(len(g)), key=lambda k: cols[k], reverse=True)
                if order != list(range(len(g))):
                    changed = True
                    newcols = [cols[k] for k in order]
                    for pos, i in enumerate(g):
                        for r, val in zip(rows, newcols[pos]):
                            r[i] = val
            if not changed:
                break
        pw = self.pw
        return tuple(sorted(sum(a * p for a, p in zip(r, pw)) for r in rows))

    def C(self, x):
        x = self.norm(x)
        r = self._C.get(x)
        if r is None:
            r = sum(self.C(y) for y in self.covers(x))
            self._C[x] = r
        return r

    def strict(self, x):
        x = self.norm(x)
        r = self._S.get(x)
        if r is not None:
            return r
        self._coarse = {}
        ups = self.coarsenings(x)
        self._coarse = {}
        acc = [0] * (self.rank + 2)
        for y in ups:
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
