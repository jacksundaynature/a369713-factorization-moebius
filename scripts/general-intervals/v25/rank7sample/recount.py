"""Recount existing rank-seven logs; do not rerun the mathematical tests."""
from collections import Counter
from pathlib import Path
import gzip, json

BASE = Path(__file__).parent / 'logs'
PARTS = [sorted(BASE.glob('f7_?.txt.gz')), [BASE / 'u7_old.txt.gz'],
         [BASE / f'u7_{i}.txt.gz' for i in (1, 2, 3)]]

def records(files):
    out = []
    for path in files:
        for line in gzip.open(path, 'rt').read().splitlines():
            fields = line.split()
            if 'S' not in fields:
                continue
            flags = tuple(s.split(':')[1] for s in
                          fields[fields.index('S') + 1:fields.index('S') + 3])
            assert len(flags) == 2
            assert all(s in ('000', '001', '010', '111') for s in flags)
            assert not any(s in line for s in ('FAIL', 'DIFF'))
            signature = tuple(tuple(sorted(map(int, s.split(','))))
                              for s in fields[2:4])
            core = (int(fields[4]), *sorted(map(int, fields[5:7])))
            out.append((fields[1], signature, core, flags))
    return out

parts = [records(files) for files in PARTS]
types = [{r[0] for r in part} for part in parts]
chosen = {}
kept = {}
conflicts = []
raw_kept = []
done = set()
for part in parts:
    here = set()
    for typ, sig, core, flags in part:
        if typ in done:
            continue
        if chosen.setdefault(typ, sig) != sig:
            continue
        here.add(typ)
        raw_kept.append((typ, core, flags))
        key = (typ, core)
        old = kept.setdefault(key, flags)
        if old != flags:
            conflicts.append((key, old, flags))
    done.update(here)

counts = Counter(s for pair in kept.values() for s in pair)
assert not conflicts
assert len(kept) == 47492
assert sum(counts.values()) == 94984
assert counts == Counter({'111': 1892, '010': 92688, '000': 400, '001': 4})
result = {
    'part_log_rows': [len(p) for p in parts],
    'part_distinct_types': [len(t) for t in types],
    'pairwise_type_intersections': {
        f'{i + 1},{j + 1}': len(types[i] & types[j])
        for i in range(3) for j in range(i + 1, 3)},
    'triple_type_intersection': len(set.intersection(*types)),
    'union_types': len(set.union(*types)),
    'old_count_without_core_deduplication': len(raw_kept),
    'distinct_elements_one_presentation_per_type': len(kept),
    'distinct_nonmark_pairs': sum(counts.values()),
    'orbit_M_N_flags': dict(sorted(counts.items())),
    'inconsistent_duplicate_flags': len(conflicts),
    'duplicate_element_rows_in_old_count': len(raw_kept) - len(kept),
    'scope': 'Log recount only; the underlying orbit, M and N computations were not rerun.'}
print(json.dumps(result, indent=2))
