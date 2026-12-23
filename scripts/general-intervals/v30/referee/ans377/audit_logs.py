"""Read-only coverage and accounting audit of the supplied census files."""
import json
import pickle
from collections import Counter
from pathlib import Path

ROOT = Path('../../author')
stage = pickle.loads(Path('../../../v27/census/stage2.pkl').read_bytes())
expected = {(i, str(k)): [p[k[0]], p[k[1]]]
            for i, (_, p, res) in enumerate(stage) for k, v in res.items()
            if not (v == ('gluing',) or v[0] == 0)}
normalize = lambda x: json.loads(json.dumps(x))
aa = [json.loads(line) for part in range(2)
      for line in (ROOT / f'AA_{part}.jsonl').read_text().splitlines()]
ab = [json.loads(line) for part in range(2)
      for line in (ROOT / f'AB_{part}.jsonl').read_text().splitlines()]
key = lambda d: (d['rec'], d['key'])
assert len(aa) == len({key(d) for d in aa}) == len(expected) == 482
assert len(ab) == len({key(d) for d in ab}) == 482
assert {key(d) for d in aa} == {key(d) for d in ab} == set(expected)
bd = {key(d): d for d in ab}
total = Counter()
formula = Counter()
negative = []
for d in aa:
    assert d['W'] == normalize(expected[key(d)])
    assert sum(d['c'].values()) == d['isos']
    assert d['cap'] == (d['isos'] >= 200)
    assert 1 <= d['isos'] <= 200
    c = d['c']
    assert bd[key(d)]['c'].get('BAD', 0) == 0
    assert bd[key(d)]['c'].get('ok', 0) == c.get('N*&B', 0) + c.get('N*', 0)
    assert sum(bd[key(d)]['c'].values()) == d['isos']
    total.update(c)
    formula.update(bd[key(d)]['c'])
    if c.get('none') or c.get('R only'):
        negative.append(d)
positive_pairs = [d for d in aa if any(d['c'].get(k) for k in ('N*&B','N*','B'))]
uncovered = [d for d in aa if d not in positive_pairs]
assert len(positive_pairs) == 481 and len(uncovered) == 1
assert uncovered[0]['isos'] == 1 and not uncovered[0]['cap']
out = {'expected_identifiers': len(expected), 'distinct_presentation_pairs':
       len({json.dumps(d['W']) for d in aa}),
       'AA_rows': len(aa), 'AB_rows': len(ab),
       'capped': sum(d['cap'] for d in aa),
       'complete': sum(not d['cap'] for d in aa),
       'maps': sum(d['isos'] for d in aa), 'classification': dict(total),
       'direct_formula_log': dict(formula),
       'positive_pairs': len(positive_pairs), 'uncovered': uncovered,
       'pairs_with_negative_maps': negative}
Path('log_audit_results.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out, indent=2))
