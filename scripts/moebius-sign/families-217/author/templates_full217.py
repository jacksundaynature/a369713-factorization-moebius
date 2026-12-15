"""Template classification with *full-vector* isolation (Lemma 3, strong form, of ANS-217).

A template: pure-core blocks c_j and decorated pairs {x_i+a_i, x_i+b_i} with fresh doubled
colours x_i.  A core value c (|c|>=2) occurring among the core projections is fully isolated if
for all sub-multisets S,T of the template blocks with equal full vector sums, S and T contain the
same number of blocks whose core projection is c.  Undecorated pairs never create relations
that change such counts (their two blocks are equal vectors in a private colour), so the test is
independent of the number b of undecorated pairs.

Usage: python3 templates_full217.py "(7,)" [max_templates]
"""
import itertools
import sys
from collections import Counter
import templates217 as T


def pair_types(kappa):
    vecs = [v for v in itertools.product(*[range(k + 1) for k in kappa])]
    zero = tuple(0 for _ in kappa)
    out = set()
    for a in vecs:
        for b in vecs:
            if a <= b and (any(a) or any(b)):
                out.add((a, b))
    return sorted(out), zero


def templates(kappa):
    """Yield (pure_blocks, pairs) with sum = kappa; pairs = tuple of (a,b) unordered (a<=b)."""
    kappa = tuple(kappa)
    pts, zero = pair_types(kappa)
    cores = [v for v in itertools.product(*[range(k + 1) for k in kappa]) if any(v)]
    cores.sort()
    # items: ('c', v) pure, ('p', (a,b)) pair; enumerate multisets with total kappa
    items = [('c', v, v) for v in cores] + [('p', ab, tuple(x + y for x, y in zip(*ab))) for ab in pts]

    def rec(rem, start, cur):
        if not any(rem):
            yield list(cur)
            return
        for i in range(start, len(items)):
            kind, data, w = items[i]
            if all(x <= y for x, y in zip(w, rem)):
                cur.append((kind, data))
                yield from rec(tuple(y - x for x, y in zip(w, rem)), i, cur)
                cur.pop()

    yield from rec(kappa, 0, [])


def blocks_of(tmpl, kdim):
    pairs = [d for k, d in tmpl if k == 'p']
    t = len(pairs)
    blocks = []
    for k, d in tmpl:
        if k == 'c':
            blocks.append(tuple(d) + (0,) * t)
    for i, (a, b) in enumerate(pairs):
        e = [0] * t
        e[i] = 1
        blocks.append(tuple(a) + tuple(e))
        blocks.append(tuple(b) + tuple(e))
    return blocks


def fully_isolated(blocks, kdim):
    cnt = Counter(blocks)
    keys = sorted(cnt)
    mults = [cnt[k] for k in keys]
    corevals = sorted({k[:kdim] for k in keys if sum(k[:kdim]) >= 2})
    if not corevals:
        return []
    table = {}
    for counts in itertools.product(*[range(m + 1) for m in mults]):
        s = [0] * len(keys[0])
        cv = Counter()
        for key, n in zip(keys, counts):
            if n:
                for j in range(len(s)):
                    s[j] += n * key[j]
                cv[key[:kdim]] += n
        sig = tuple(cv[c] for c in corevals)
        table.setdefault(tuple(s), set()).add(sig)
    iso = []
    for idx, c in enumerate(corevals):
        if all(len({sig[idx] for sig in sigs}) == 1 for sigs in table.values()):
            iso.append(c)
    return iso


def main(kappa, limit=None):
    kappa = tuple(kappa)
    kdim = len(kappa)
    total = core_irr = full_irr = 0
    examples = []
    for n, tmpl in enumerate(templates(kappa)):
        if limit and n >= limit:
            break
        total += 1
        C = []
        for k, d in tmpl:
            if k == 'c':
                C.append(d)
            else:
                C.extend(x for x in d if any(x))
        C = tuple(sorted(C))
        if [c for c, m in T.isolated_values(C) if sum(c) >= 2]:
            continue
        core_irr += 1
        bl = blocks_of(tmpl, kdim)
        if fully_isolated(bl, kdim):
            continue
        full_irr += 1
        if len(examples) < 8:
            examples.append(tmpl)
    print('kappa', kappa, 'templates', total, 'core-irreducible', core_irr, 'fully irreducible', full_irr)
    for e in examples:
        print('  ', e)


if __name__ == '__main__':
    main(eval(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else None)
