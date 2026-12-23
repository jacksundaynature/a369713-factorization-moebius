"""Audit saved census records, without re-enumerating symbolic types."""
from collections import Counter
from pathlib import Path
import pickle
import re

root = Path('../census')
records = pickle.loads((root/'stage2.pkl').read_bytes())
sizes = Counter(len(g) for g, _, _ in records)
raw_groups = []
totals = [0,0,0]
batches = 0
for path in sorted(root.glob('c_*.out')):
    for line in path.read_text().splitlines():
        if line.startswith('SPLIT '):
            raw_groups.append(tuple(int(x.rsplit(':',1)[1]) for x in line.split()[1:]))
        match = re.fullmatch(r'groups (\d+) diagram classes (\d+) counterexamples (\d+)', line)
        if match:
            batches += 1
            totals = [a+int(b) for a,b in zip(totals,match.groups())]
assert set(raw_groups) == {g for g, _, _ in records}
assert len(raw_groups) == len(set(raw_groups)) == 470
assert sizes == {2:460,3:9,4:1}
assert batches == 237 and totals[:2] == [821612,822093]
labels = Counter()
incomplete = Counter()
excluded_groups = []
for g, ps, comparisons in records:
    assert set(g) == set(ps)
    assert len(comparisons) == len(g)*(len(g)-1)//2
    for pair, result in comparisons.items():
        assert result != ('gluing',)
        n, full, witnesses = result
        if n == 0:
            label = 'nonisomorphic diagrams'
            excluded_groups.append(g)
            assert full
        else:
            ns = any(k.startswith('N*') for k in witnesses)
            bp = any("B'" in k for k in witnesses)
            label = ('both positive' if ns and bp else 'N* positive only' if ns
                     else "B' positive only" if bp else 'neither positive')
        labels[label] += 1
        if not full:
            incomplete[label] += 1
assert labels == {'both positive':443,'N* positive only':37,
                  "B' positive only":1,'neither positive':1,'nonisomorphic diagrams':11}
assert len(excluded_groups) == len(set(excluded_groups)) == 11
assert all(len(g) == 2 for g in excluded_groups)
assert sum(labels.values()) == 493
assert sum(v for k,v in labels.items() if k != 'nonisomorphic diagrams') == 482
assert incomplete['N* positive only'] == 24
print('batch summaries', batches, 'comparison groups', totals[0],
      'local-gluing classes', totals[1], 'counterexample records', totals[2])
print('split group sizes', dict(sizes), 'all raw/saved groups match')
print('class pair labels', dict(labels))
print('excluded diagrams: 11 distinct two-class groups')
print('incomplete isomorphism enumeration', dict(incomplete))
print('positive N*/B witnesses recorded for', 443+37+1, 'of 482 pairs')
print('SAVED-RECORD AUDIT PASS; type enumeration and general witness validity not repeated')
