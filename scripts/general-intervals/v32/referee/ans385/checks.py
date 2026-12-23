"""Independent finite checks for REQ-385, using only standard-library code."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import hashlib
import io
import json
from pathlib import Path
import random
import runpy
from contextlib import redirect_stdout

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def multiset(classes):
    return sum((Counter(c) for c in classes), Counter())


def realizations(entries, targets):
    """Enumerate every multiset partition with the given class sums, including singletons."""
    cnt = Counter(entries)
    values = sorted(cnt)
    caps = tuple(cnt[v] for v in values)
    mid = len(values) // 2

    def halves(lo, hi):
        result = defaultdict(list)
        for a in product(*(range(caps[i] + 1) for i in range(lo, hi))):
            result[sum(values[i] * a[i - lo] for i in range(lo, hi))].append(a)
        return result

    left, right = halves(0, mid), halves(mid, len(values))
    candidates = {}
    for target in set(targets):
        candidates[target] = tuple(
            a + b
            for s, tuples in left.items()
            for b in right.get(target - s, ())
            for a in tuples
        )
    goals = tuple(sorted(targets))

    @lru_cache(None)
    def dfs(i, remain, last):
        if i == len(goals):
            return ((),) if not any(remain) else ()
        answer = []
        for a in candidates[goals[i]]:
            if i and goals[i] == goals[i - 1] and a < last:
                continue
            if all(x <= y for x, y in zip(a, remain)):
                for tail in dfs(i + 1, tuple(y - x for x, y in zip(a, remain)), a):
                    answer.append((a,) + tail)
        return tuple(answer)

    return tuple(sorted({tuple(sorted(
        tuple(v for v, n in zip(values, a) for _ in range(n)) for a in r
    )) for r in dfs(0, caps, ())}))


def elementary_checks(reals, entries, targets):
    W = Counter(entries)
    groups = set()
    for r in reals:
        assert multiset(r) == W
        assert Counter(map(sum, r)) == Counter(targets)
        for c in r:
            cc = Counter(c)
            vals = sorted(cc)
            for a in product(*(range(cc[v] + 1) for v in vals)):
                if sum(a) >= 2:
                    groups.add(tuple(v for v, n in zip(vals, a) for _ in range(n)))
    return {
        'realizations': len(reals),
        'elements': sum(W.values()),
        'classes_each': sorted({len(r) for r in reals}),
        'reduced': not (set(entries) & set(targets)),
        'sum_free': all(sum(g) not in W for g in groups),
        'pair_classes': sorted({c for r in reals for c in r if len(c) == 2}),
        'common_classes': sorted(set.intersection(*(set(r) for r in reals))),
        'reals': reals,
    }


def partitions(total, minimum=1, length=()):
    if total == 0:
        if 2 <= len(length) <= 4:
            yield length
        return
    if len(length) == 4:
        return
    for a in range(minimum, total + 1):
        yield from partitions(total - a, a, length + (a,))


def check_exchange():
    tested = 0
    counts = Counter()
    for u in range(1, 21):
        for F in partitions(2 * u):
            if F.count(u) > 1:
                continue
            for v in range(1, 21):
                if v == u:
                    continue
                old = ((u, u, u, v), F)
                new = ((u, u), F + (u, v))
                assert multiset(old) == multiset(new)
                assert Counter(map(sum, old)) == Counter(map(sum, new))
                assert Counter(F + (u, v)) != Counter((u, u, u, v))
                counts[F.count(u)] += 1
                tested += 1
    return {'u_and_v': [1, 20], 'F_sizes': [2, 4], 'F_sum': '2u',
            'cases': tested, 'cases_by_u_multiplicity_in_F': dict(counts)}


def audit_author_program():
    path = ROOT / 'author/chkW.py'
    # Run the inspected author script separately from the independent calculations.
    buffer = io.StringIO()
    with redirect_stdout(buffer):
        ns = runpy.run_path(str(path), run_name='__main__')
    rng = random.Random(1)
    draws = accepted = u_once = 0
    for _ in range(200000):
        u = rng.randint(3, 40)
        v = rng.randint(1, 60)
        F = [rng.randint(1, 2 * u) for _ in range(rng.randint(2, 4))]
        draws += 1
        if v == u or u in F or sum(F) != 2 * u:
            continue
        accepted += 1
        u_once += F.count(u) == 1
    assert accepted == ns['n']
    return {'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'draws': draws, 'accepted': accepted, 'accepted_with_one_u': u_once,
            'stdout': buffer.getvalue()}


def main():
    A1 = [(19, 161, 254), (25, 90, 167, 181), (50, 159, 159, 159),
          (56, 161, 174), (71, 161, 222), (101, 161, 270), (139, 286, 309)]
    A0 = [(19, 222, 286), (25, 159, 270), (50, 159, 254), (56, 167, 309),
          (71, 139, 181), (90, 161, 161, 161, 161), (101, 159, 174)]
    B1 = [(20, 100, 147, 305), (55, 196, 286), (141, 150, 286),
          (168, 179, 286), (214, 253, 286), (242, 249, 286),
          (269, 269), (269, 269, 340)]
    B0 = [(20, 286, 286, 286), (55, 253, 269), (100, 196, 242),
          (141, 147, 249), (150, 214, 269), (168, 269, 340),
          (179, 269, 305), (286, 286)]
    data = {}
    for name, r1, r0 in [('A', A1, A0), ('B', B1, B0)]:
        assert multiset(r1) == multiset(r0)
        W = tuple(multiset(r1).elements())
        y = tuple(map(sum, r1))
        rs = realizations(W, y)
        assert set(rs) == {tuple(sorted(r1)), tuple(sorted(r0))}
        data[name] = elementary_checks(rs, W, y)
        T = (10**6, 10**12, 10**18)
        ers = realizations(W + T, y + (sum(T),))
        assert set(ers) == {tuple(sorted(r + (T,))) for r in rs}
        data[name + '_common_triple'] = elementary_checks(ers, W + T, y + (sum(T),))
    unit = [(286, 286), (20, 286, 286, 286)]
    overlaps = lambda a, b: sum((Counter(a) & Counter(b)).values()) >= 2
    assert not any(overlaps(c, e) for c in B1 for e in unit)
    assert not any(overlaps(c, e) for c in B0 if c not in unit for e in unit)
    partners = {str(e): [c for c in B1 if sum(c) == sum(e)] for e in unit}
    assert all(partners.values())
    assert all(not (set(e) & set(c)) for e in unit for c in B1 if sum(c) == sum(e))
    assert (269, 269) not in B0
    assert sum(286 in c for c in B1) == 5
    data['independent_U2_count_checks'] = {
        'unit_U1_on_both_realizations': True,
        'partners': partners,
        'partners_disjoint': True,
        'X_classes': 5,
        'q_equals_X': False,
        'Y_equals_p': False,
        'Y_equals_q': False,
        'pp_in_R0': False,
    }
    u, v, x, z = 1000, 10000, 100000, 1000000
    P1 = [(101, 103, 113), (107, 109, 127)]
    P0 = [(101, 107, 109), (103, 113, 127)]
    for name, r1, r0 in [
        ('old_counter_A', P1 + [(u,u,u,v), (x,x,x,x,z)],
         P0 + [(u,u,u,v), (x,x,x,x,z)]),
        ('old_counter_B', P1 + [(u,u), (u,u,v), (x,x), (x,x,x,z)],
         P0 + [(u,u), (u,u,v), (x,x), (x,x,x,z)])
    ]:
        W = tuple(multiset(r1).elements())
        y = tuple(map(sum, r1))
        rs = realizations(W, y)
        assert set(rs) == {tuple(sorted(r1)), tuple(sorted(r0))}
        data[name] = elementary_checks(rs, W, y)
    data['exchange'] = check_exchange()
    data['author_program'] = audit_author_program()
    data['moveW_sha256'] = '36e7193f63aac3b3c7b408bd830ce07a7b5562ff6ad49db18d5681c54f4f61be'  # the submitted note, not included
    (HERE / 'checks.json').write_text(json.dumps(data, indent=2) + '\n')
    for name, record in data.items():
        if isinstance(record, dict):
            print(name, json.dumps({k:v for k,v in record.items() if k != 'reals'}))
        else:
            print(name, record)


if __name__ == '__main__':
    main()
