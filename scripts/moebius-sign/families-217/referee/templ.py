"""Independent recount of the template tables of ANS-217 Section 4.2, and the class condition.

usage: python3 templ.py class
       python3 templ.py core "(7,)"          core-isolation per core multiset, template counts
       python3 templ.py full "(7,)"          + full-vector isolation per template (difference DP)
Method (different from REQ-217): isolation is decided by a signed difference DP: a value c is
NOT isolated iff some integer combination sum d_i v_i = 0 with |d_i| <= mult_i has d_c != 0.
For full isolation a decorated pair {x+a, x+b} contributes only 0 or +-(a-b) (after cancelling
common occurrences), with c-count difference +-([a=c]-[b=c]).
"""
import itertools
import sys
from collections import Counter

FAM = [(7,), (6, 4), (5, 4, 3), (4, 4, 4)]


def contained(a, b):
    a = sorted(a, reverse=True)
    b = sorted(b, reverse=True)
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))


def subcores():
    out = set()
    for F in FAM:
        for t in itertools.product(*[range(0, f + 1) for f in F]):
            p = tuple(sorted([x for x in t if x >= 3], reverse=True))
            if p:
                out.add(p)
    return sorted(out)


def class_check():
    cores = subcores()
    print('subcores with all parts >= 3:', len(cores), cores)
    bad = 0
    tested = 0
    for k in cores:
        for c in itertools.product(*[range(x + 1) for x in k]):
            if sum(c) < 2:
                continue
            n = 1
            while all(n * ci <= ki for ci, ki in zip(c, k)):
                parts = [ki - n * ci for ci, ki in zip(c, k)] + [n]
                parts = [p for p in parts if p >= 3]
                tested += 1
                if not any(contained(parts, F) for F in FAM):
                    bad += 1
                    print('CLASS FAIL', k, c, n, parts)
                n += 1
    print('class check: (core, c, n) triples tested', tested, 'failures', bad)


def vpartitions(kappa):
    vecs = sorted(t for t in itertools.product(*[range(x + 1) for x in kappa]) if any(t))
    out = []

    def rec(rem, start, cur):
        if not any(rem):
            out.append(tuple(cur))
            return
        for i in range(start, len(vecs)):
            b = vecs[i]
            if all(x <= y for x, y in zip(b, rem)):
                cur.append(b)
                rec(tuple(y - x for x, y in zip(b, rem)), i, cur)
                cur.pop()

    rec(tuple(kappa), 0, [])
    return out


def not_isolated_dp(items, c, dim):
    """items: list of (options) where options is a list of (Dvec, cdiff) alternatives (incl zero).
    Return True iff some choice gives D = 0 and cdiff != 0."""
    zero = (0,) * dim
    states = {(zero, 0)}
    for opts in items:
        new = set()
        for (D, cd) in states:
            for (d, e) in opts:
                new.add((tuple(x + y for x, y in zip(D, d)), cd + e))
        states = new
    return any(D == zero and cd != 0 for D, cd in states)


def core_items(C, c):
    cnt = Counter(C)
    items = []
    for val, m in cnt.items():
        opts = []
        for d in range(-m, m + 1):
            opts.append((tuple(d * x for x in val), d if val == c else 0))
        items.append(opts)
    return items


def core_isolated_values(C):
    dim = len(C[0])
    return [c for c in set(C) if sum(c) >= 2 and not not_isolated_dp(core_items(C, c), c, dim)]


def pair_types(vals, dim):
    zero = (0,) * dim
    pool = sorted(vals) + [zero]
    out = []
    for i in range(len(pool)):
        for j in range(i, len(pool)):
            if pool[i] == zero and pool[j] == zero:
                continue
            out.append((pool[i], pool[j]))
    return out


def templates_with_C(C):
    """Yield (pure multiset, list of pairs) with core multiset exactly C."""
    dim = len(C[0])
    cnt = Counter(C)
    vals = sorted(cnt)
    pts = pair_types(vals, dim)

    def use(p):
        u = Counter()
        for x in p:
            if any(x):
                u[x] += 1
        return u

    uses = [use(p) for p in pts]

    def rec(i, rem, cur):
        if i == len(pts):
            pure = []
            for v_ in vals:
                pure += [v_] * rem[v_]
            yield pure, list(cur)
            return
        yield from rec(i + 1, rem, cur)
        u = uses[i]
        r = Counter(rem)
        k = 0
        while all(r[x] >= u[x] for x in u):
            for x in u:
                r[x] -= u[x]
            k += 1
            cur.extend([pts[i]] * k)
            yield from rec(i + 1, Counter(r), cur)
            del cur[len(cur) - k:]

    yield from rec(0, Counter(cnt), [])


def count_templates_with_C(C):
    dim = len(C[0])
    cnt = Counter(C)
    vals = sorted(cnt)
    mult = [cnt[v_] for v_ in vals]
    pts = pair_types(vals, dim)
    base = []
    M = 1
    for m in mult:
        base.append(M)
        M *= m + 1
    f = [0] * M
    f[0] = 1
    digs = [[(u // base[i]) % (mult[i] + 1) for i in range(len(vals))] for u in range(M)]
    for p in pts:
        t = [0] * len(vals)
        for x in p:
            if any(x):
                t[vals.index(x)] += 1
        off = sum(t[i] * base[i] for i in range(len(vals)))
        for u in range(M):
            if all(digs[u][i] >= t[i] for i in range(len(vals))):
                f[u] += f[u - off]
    return sum(f)


def fully_has_isolated(pure, pairs, C):
    dim = len(C[0])
    zero = (0,) * dim
    for c in set(C):
        if sum(c) < 2:
            continue
        items = []
        pc = Counter(pure)
        for val, m in pc.items():
            items.append([(tuple(d * x for x in val), d if val == c else 0) for d in range(-m, m + 1)])
        for (a, b) in pairs:
            if a == b:
                continue
            d = tuple(x - y for x, y in zip(a, b))
            e = (1 if a == c else 0) - (1 if b == c else 0)
            items.append([(zero, 0), (d, e), (tuple(-x for x in d), -e)])
        if not not_isolated_dp(items, c, dim):
            return True
    return False


if __name__ == '__main__':
    if sys.argv[1] == 'class':
        class_check()
        sys.exit()
    kappa = eval(sys.argv[1 + 1])
    Cs = vpartitions(kappa)
    total = 0
    surv_C = []
    surv_T = 0
    for C in Cs:
        n = count_templates_with_C(C)
        total += n
        if not core_isolated_values(C):
            surv_C.append(C)
            surv_T += n
    print(kappa, 'core multisets', len(Cs), 'templates', total, 'C without core-isolated value', len(surv_C),
          'templates on them', surv_T)
    if len(surv_C) <= 8:
        print('   surviving C:', [sorted(C, reverse=True) for C in surv_C])
    if sys.argv[1] == 'full':
        full_surv = 0
        enum = 0
        part = sys.argv[3] if len(sys.argv) > 3 else '0/1'
        pi, pk = map(int, part.split('/'))
        for ci, C in enumerate(surv_C):
            if ci % pk != pi:
                continue
            for pure, pairs in templates_with_C(C):
                enum += 1
                if not fully_has_isolated(pure, pairs, C):
                    full_surv += 1
        print(kappa, 'part', part, 'enumerated', enum, 'templates with no fully isolated value of mass >= 2:', full_surv)
