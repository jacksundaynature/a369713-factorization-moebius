"""Exact rational certificates explaining missing far realizations."""
from fractions import Fraction
import collections
import json
from audit import HERE, read_pickle, form_matrix, limits, ray_for, choose_realizations, read_data


def rank(rows, n):
    a = [list(map(Fraction, row)) for row in rows]
    pivot = 0
    for j in range(n):
        found = next((i for i in range(pivot, len(a)) if a[i][j]), None)
        if found is None:
            continue
        a[pivot], a[found] = a[found], a[pivot]
        divisor = a[pivot][j]
        a[pivot] = [v / divisor for v in a[pivot]]
        for i in range(len(a)):
            if i != pivot:
                factor = a[i][j]
                a[i] = [v - factor * w for v, w in zip(a[i], a[pivot])]
        pivot += 1
    return pivot


def main():
    import gzip
    from audit import SOURCE, freeze
    with gzip.open(SOURCE / 'cert_types.json.gz', 'rt') as f:
        cert = json.load(f)
    entry_counts = collections.Counter(freeze(e['type']) for e in cert['entries'])
    result = {}
    for cd, cs in ((4, 6), (6, 8)):
        reps = read_pickle(HERE / f'reps_{cd}_{cs}.pkl')
        counts = collections.Counter()
        ranges = collections.defaultdict(list)
        for t, rep in reps.items():
            k, f, obs = t
            rows = [r for r, o, cap in zip(form_matrix(k), obs, limits(k, cd, cs)) if abs(o) < cap]
            n = len(form_matrix(k)[0])
            rr = rank(rows, n)
            small, other, ray = choose_realizations(t, rep, cd, cs)
            from local_math import weight, type_of
            coarse = type_of(*small)
            in_table = coarse in entry_counts
            counts['types'] += 1
            counts['types_over_table'] += in_table
            if ray is None:
                # Full rank of exact equalities proves uniqueness over R,
                # hence over nonnegative integers, without relying on ray search.
                assert rr == n and rep[2] == 1 and small == other
                category = 'unique'
                ranges['unique_a'].append(small[1])
                ranges['unique_weight'].append(weight(small[0]))
            elif weight(other[0]) >= 400:
                category = 'far_weight'
            else:
                # The weight functional is in the row span of exact equalities.
                ws = (3, 2, 1, 0) if k == 3 else (1,) * k + (0,)
                assert rank(rows + [ws], n) == rr
                category = 'fixed_weight_unbounded_slack'
                ranges['fixed_weight'].append(weight(small[0]))
            counts[category + '_types'] += 1
            counts[category + '_types_over_table'] += in_table
            if (cd, cs) == (4, 6):
                counts[category + '_entries'] += entry_counts.get(t, 0)
        result[f'{cd}_{cs}'] = {'counts': dict(counts), 'ranges': {k:[min(v), max(v)] for k,v in ranges.items()}}
    (HERE / 'realization_classification.json').write_text(json.dumps(result, indent=2))
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
