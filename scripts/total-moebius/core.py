"""Support-reduced computation of M(lambda) (second, independent method).

Poset P_d: finite multisets of vectors v in N^d with |v| >= 2 (singletons deleted).
Q <= P iff the blocks of Q can be packed into the blocks of P with coordinatewise
capacity.  w(P) = mu(empty, P).  M(lambda) = w({lambda}) for |lambda| >= 2.

Support lemma (ANS-120 Thms 1-2, re-proved for d colours in the report):
  * any block of size 2 ("atom") occurring twice  -> w = 0
  * any pure block s*e_i with s >= 3               -> w = 0
  * w(C + S) = (-1)^{|S|} w(C) for a core C and a set S of distinct atoms.
Core blocks: |v| >= 3 and at least two nonzero coordinates.

Recurrence: w(C) = - sum_{(Q,S) != (C,{}) , Q+S <= C} (-1)^{|S|} w(Q).
"""
import sys, itertools, json
from functools import lru_cache

sys.setrecursionlimit(10000)


def vec_le(a, b):
    return all(x <= y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def is_core_block(v):
    return sum(v) >= 3 and sum(1 for x in v if x) >= 2


def is_atom(v):
    return sum(v) == 2


class Solver:
    def __init__(self, d):
        self.d = d
        self.w = {}
        self.fill_cache = {}

    def items_le(self, cap):
        """core blocks and atoms that fit in cap, in a fixed order"""
        cores, atoms = [], []
        for v in itertools.product(*[range(c + 1) for c in cap]):
            if is_core_block(v):
                cores.append(v)
            elif is_atom(v):
                atoms.append(v)
        return cores, atoms

    def fillings(self, cap):
        """all (core multiset, atom set) with total <= cap (atoms distinct).
        returned as set of (tuple sorted cores, tuple sorted atoms)"""
        if cap in self.fill_cache:
            return self.fill_cache[cap]
        cores, atoms = self.items_le(cap)
        items = [(v, True) for v in cores] + [(v, False) for v in atoms]
        out = []

        def rec(i, rem, cs, as_):
            if i == len(items):
                out.append((tuple(sorted(cs)), tuple(sorted(as_))))
                return
            v, multi = items[i]
            rec(i + 1, rem, cs, as_)
            r = rem
            k = 0
            while vec_le(v, r):
                r = sub(r, v)
                k += 1
                if multi:
                    rec(i + 1, r, cs + [v] * k, as_)
                else:
                    rec(i + 1, r, cs, as_ + [v])
                    break

        rec(0, cap, [], [])
        res = set(out)
        self.fill_cache[cap] = res
        return res

    def predecessors(self, P):
        """set of (Q,S) with Q+S <= P (packing), atoms in S distinct"""
        states = {((), ())}
        for B in P:
            fl = self.fillings(B)
            new = set()
            for (q1, s1) in states:
                for (q2, s2) in fl:
                    if s1 and s2 and set(s1) & set(s2):
                        continue
                    new.add((tuple(sorted(q1 + q2)), tuple(sorted(s1 + s2))))
            states = new
        return states

    def W(self, P):
        """w of a core multiset P (sorted tuple of core blocks)"""
        if P in self.w:
            return self.w[P]
        if not P:
            return 1
        tot = 0
        for (Q, S) in self.predecessors(P):
            if Q == P and not S:
                continue
            val = self.W(Q)
            if val:
                tot += -val if len(S) % 2 else val
        res = -tot
        self.w[P] = res
        return res


def total_mu(lam):
    lam = tuple(lam)
    n = sum(lam)
    if n <= 1:
        return 1
    if n == 2:
        return -1
    nz = sum(1 for x in lam if x)
    if nz == 1:
        return 0  # pure block of size >= 3
    S = Solver(len(lam))
    return S.W((lam,))


if __name__ == "__main__":
    lam = tuple(int(x) for x in sys.argv[1:])
    print(json.dumps({"shape": lam, "M": total_mu(lam)}))
