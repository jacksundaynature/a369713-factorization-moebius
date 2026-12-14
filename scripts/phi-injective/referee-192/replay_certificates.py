"""Replay saved nonsingular minors with a separate modular determinant routine."""
import hashlib
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


def determinant(columns, rows, selected, prime):
    # Use descending row pivots, unlike the ascending pivots in construction.
    order = {r: i for i, r in enumerate(rows)}
    pivots = {}
    pivorder = []
    product = 1
    for j in selected:
        v = {order[int(r)]: a % prime for r, a in columns[j].items()
             if int(r) in order and a % prime}
        while v:
            i = max(v)
            a = v[i]
            if i not in pivots:
                product = product * a % prime
                inv = pow(a, -1, prime)
                pivots[i] = {r: b * inv % prime for r, b in v.items()}
                pivorder.append(i)
                break
            for r, b in pivots[i].items():
                new = (v.get(r, 0) - a * b) % prime
                if new:
                    v[r] = new
                else:
                    v.pop(r, None)
        else:
            return 0
    assert len(rows) == len(selected) == len(pivots)
    inversions = sum(pivorder[i] > pivorder[j] for i in range(len(pivorder)) for j in range(i + 1, len(pivorder)))
    return product * (-1 if inversions % 2 else 1) % prime


def prime(p):
    return p >= 2 and all(p % d for d in range(2, math.isqrt(p) + 1))


assert prime(1000003) and prime(1000033)
results = []
minorchecks = []
for file in sorted(HERE.glob('certificate_*.json')):
    doc = json.loads(file.read_text())
    r = doc['result']
    results.append(r)
    for cert in doc['certificates']:
        det = determinant(doc['matrix'], cert['rows'], cert['cols'], cert['prime'])
        assert det != 0
        assert len(cert['rows']) == r['rank']
        minorchecks.append(dict(mu=r['mu'], prime=cert['prime'], size=r['rank'], determinant=det))
assert len(results) == 29
assert [sum(sum(r['mu']) == m for r in results) for m in range(1, 7)] == [1, 2, 3, 5, 7, 11]
kernelresults = []
for file in sorted(HERE.glob('kernel_*.json')):
    doc = json.loads(file.read_text())
    r = doc['result']
    det = determinant(doc['columns'], doc['rows'], doc['pivot_columns'], 1000003)
    assert det != 0
    assert len(doc['columns']) == r['K_top'] == r['boundary_rank']
    kernelresults.append(r)
    minorchecks.append(dict(mu=r['mu'], type='kernel_boundary', size=r['K_top'], determinant=det))
assert len(kernelresults) == 29
lifts = [json.loads(f.read_text()) for f in sorted(HERE.glob('lifts_*.json'))]
assert len(lifts) == 15
assert all(sum(r['mu']) == 7 and r['unique_lift_orbit'] and r['distinct_target_chains'] for r in lifts)
series = json.loads((HERE / 'series_results.json').read_text())
assert len(series) == 61 and all(r['b'] - r['p'] == r['h'] for r in series)
summary = dict(
    shapes=29, shapes_mass7_lifts=15,
    critical_chains_mass1_to6=sum(r['N'] for r in results),
    critical_chains_mass7=sum(r['critical_chains'] for r in lifts),
    fixed_critical_chains_mass1_to6=sum(r['critical_fixed'] for r in results),
    top_X_cells=sum(r['X_top'] for r in results),
    top_Y_cells=sum(r['Y_top'] for r in results),
    top_Z_cells=sum(r['Z_top'] for r in results),
    all_augmented_X_cells=sum(r['all_augmented_cells_checked'] for r in results),
    full_path_cycles=sum(r['full_path_cycles_checked'] for r in results),
    direct_path_permutation_evaluations_mass1_to5=sum(r['path_permutations_evaluated'] for r in results if r['m'] <= 5),
    K_top_columns=sum(r['K_top'] for r in kernelresults),
    minors_replayed=len(minorchecks),
    peak_rss_bytes=max(r['peak_rss_bytes'] for r in results + kernelresults + lifts),
    largest_shape_seconds=max(r['seconds'] for r in results + kernelresults + lifts),
    all_checks_passed=True)
hashes = {f.name: hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(HERE.iterdir()) if f.is_file() and f.name != 'verification.json'}
(HERE / 'verification.json').write_text(json.dumps(dict(summary=summary, minors=minorchecks, hashes=hashes), indent=2))
print(json.dumps(summary, indent=2))
print('TABLE: mu | N | t | rank | K_top')
by_mu = {tuple(r['mu']): r for r in kernelresults}
for r in sorted(results, key=lambda r: (r['m'], tuple(-x for x in r['mu']))):
    print(r['mu'], r['N'], r['t'], r['rank'], by_mu[tuple(r['mu'])]['K_top'])
