"""Classify the decorated templates of ANS-200 Section 3 by the isolated-value recoding (Lemma 3 of ANS-217).

For a core kappa, a template is a lower-endpoint normal form minus its undecorated pairs:
pure-core blocks c_j and decorated pairs {x+a, x+b} (a+b != 0).  Its core multiset C is the
multiset of nonzero vectors among the c_j, a_i, b_i; C is a vector partition of kappa.

A value c of C is *isolated* if, for all sub-multisets S, T of C with equal sums, S and T
contain the same number of copies of c.  Lemma 3 says that if an isolated value has mass >= 2
then every interval above every lower endpoint with that template reduces to smaller core mass.

Output: total templates (must match ANS-200 eq. (3)), templates whose core multiset has no
isolated value of mass >= 2 ("irreducible"), the irreducible core multisets, and a check that
every recoded content stays inside the class of the four families.
"""
import itertools
import sys
from collections import Counter
from functools import lru_cache

FAMILY_CORES = [(7,), (6, 4), (5, 4, 3), (4, 4, 4)]


def vector_partitions(kappa):
    vecs = [v for v in itertools.product(*[range(k + 1) for k in kappa]) if any(v)]
    vecs.sort()
    out = []

    def rec(rem, start, cur):
        if not any(rem):
            out.append(tuple(cur))
            return
        for i in range(start, len(vecs)):
            v = vecs[i]
            if all(x <= y for x, y in zip(v, rem)):
                cur.append(v)
                rec(tuple(y - x for x, y in zip(v, rem)), i, cur)
                cur.pop()

    rec(tuple(kappa), 0, [])
    return out


def sums_by_counts(C):
    vals = sorted(Counter(C).items())
    keys = [v for v, _ in vals]
    mults = [m for _, m in vals]
    table = {}
    for counts in itertools.product(*[range(m + 1) for m in mults]):
        s = [0] * len(keys[0])
        for c, n in zip(keys, counts):
            for k in range(len(s)):
                s[k] += n * c[k]
        table.setdefault(tuple(s), []).append(counts)
    return keys, mults, table


def isolated_values(C):
    keys, mults, table = sums_by_counts(C)
    iso = []
    for idx, c in enumerate(keys):
        if all(len({cnt[idx] for cnt in lst}) == 1 for lst in table.values()):
            iso.append((c, mults[idx]))
    return iso


def contained(shape, big):
    a = sorted(shape, reverse=True)
    b = sorted(big, reverse=True)
    if len(a) > len(b):
        return False
    return all(x <= y for x, y in zip(a, b))


def in_family_class(core_parts):
    """core_parts: parts >= 3 of a shape whose other parts are 2 or 1.  Contained in (F, 2^M)?"""
    return any(contained(core_parts, F) for F in FAMILY_CORES)


def recoded_core(kappa, c, n):
    res = [k - n * x for k, x in zip(kappa, c)]
    parts = [p for p in res if p >= 3]
    if n >= 3:
        parts.append(n)
    return tuple(sorted(parts, reverse=True))


def structures(C):
    """Number of templates with core multiset C: each copy of a value is pure, a half-decorated
    end (x+c | x), or one end of a fully decorated pair {x+c, x+c'}; counted as multisets."""
    items = sorted(Counter(C).items())
    keys = [k for k, _ in items]
    # Count multisets of items: pure(i), half(i), full(i,j) i<=j, using exactly mult copies.
    # Do it by a DP over item types with remaining-multiplicity vector state.
    types = []
    for i in range(len(keys)):
        types.append((i,))      # pure
        types.append((i, 'h'))  # half
    for i in range(len(keys)):
        for j in range(i, len(keys)):
            types.append((i, j))

    def use(t):
        u = [0] * len(keys)
        if len(t) == 1 or t[1] == 'h':
            u[t[0]] += 1
        else:
            u[t[0]] += 1
            u[t[1]] += 1
        return tuple(u)

    uses = [use(t) for t in types]

    @lru_cache(maxsize=None)
    def rec(ti, rem):
        if not any(rem):
            return 1
        if ti == len(types):
            return 0
        total = 0
        u = uses[ti]
        r = list(rem)
        while all(x >= 0 for x in r):
            total += rec(ti + 1, tuple(r))
            r = [x - y for x, y in zip(r, u)]
        return total

    mults = tuple(m for _, m in items)
    return rec(0, mults)


def main(kappa):
    kappa = tuple(kappa)
    total = 0
    irr_total = 0
    irr_cores = []
    class_ok = True
    for C in vector_partitions(kappa):
        s = structures(C)
        total += s
        iso = [(c, n) for c, n in isolated_values(C) if sum(c) >= 2]
        for c, n in iso:
            if not in_family_class(recoded_core(kappa, c, n)):
                class_ok = False
                print('CLASS FAIL', kappa, C, c, n, recoded_core(kappa, c, n))
        if not iso:
            irr_total += s
            irr_cores.append((C, s))
    print('kappa', kappa, 'templates', total, 'irreducible templates', irr_total,
          'irreducible core multisets', len(irr_cores), 'of', len(vector_partitions(kappa)),
          'recoding stays in class', class_ok)
    if len(sys.argv) > 2 and sys.argv[2] == 'list':
        for C, s in irr_cores:
            print('  ', C, s)


if __name__ == '__main__':
    main(eval(sys.argv[1]))
