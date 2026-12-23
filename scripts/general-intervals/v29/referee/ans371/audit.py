"""Audit supplied search logs and selected finite census examples, offline."""
from pathlib import Path
from collections import Counter
import contextlib
import io
import json
import pickle
import re
import runpy

with contextlib.redirect_stdout(io.StringIO()):
    c = runpy.run_path(str(Path(__file__).with_name('check.py')))

System, all_isos, admissible = (c[k] for k in ('System', 'all_isos', 'admissible'))
check_nstar = c['check_nstar']
base = Path('../../author')
out = {}
logs = ['testO_0a.log', 'testO_1a.log', 'testO_0b.log', 'testO_1b.log']
totals = Counter()
out['direct_search_logs'] = {}
for name in logs:
    text = (base / name).read_text()
    record = {}
    record['finished_pairs'] = int(re.search(r'pairs finished (\d+)', text)[1])
    record['Nstar'] = int(re.search(r'^(\d+) N\*$', text, re.M)[1])
    record['cap_reached'] = int(re.search(r"^(\d+) \('isos per pair', 'cap reached'\)", text, re.M)[1])
    record['complete'] = int(re.search(r"^(\d+) \('isos per pair', 'complete'\)", text, re.M)[1])
    for label, bp in [('Bprime', 'True'), ('unrecognized', 'False')]:
        match = re.search(r"^(\d+) \('not N\*', \"B'\", " + bp + r", 'R', " + bp + r"\)", text, re.M)
        record[label] = int(match[1]) if match else 0
    totals.update(record)
    out['direct_search_logs'][name] = record
assert totals['Nstar'] == 7984 and totals['Bprime'] == 18 and totals['unrecognized'] == 10
assert totals['finished_pairs'] == 468
assert totals['cap_reached'] == 219 and totals['complete'] == 249
out['direct_search_totals'] = dict(totals)
data = pickle.loads((Path('../../../v27/census/stage2.pkl')).read_bytes())
hist = Counter(sum(v != ('gluing',) and v[0] != 0 for v in res.values()) for _, _, res in data)
assert sum(n*k for n, k in hist.items()) == 482
out['census_record_histogram'] = dict(hist)

# Complete isomorphism lists for the four explicitly described residual pairs.
examples = [
    ('5.2', (30,30,34,34,34,34,34,51,51,51,72,180), (64,102,102,153,214),
     (6,6,6,10,10,10,15,15,15,24,60), (30,30,45,72), 8, 4),
    ('5.3', (30,48,48,72,73,73,73,108,111,111,111,114), (96,102,219,222,333),
     (16,20,20,20,21,44,44,44,72,72,72), (60,88,132,165), 4, 2),
    ('5.4', (24,24,24,29,29,29,29,43,43,43,57), (72,86,87,129),
     (43,43,43,43,43,48,48,48,81,81,81,114), (91,91,129,162,243), 2, 1),
    ('5.5', (5,5,5,5,8,8,8,12,12,12,19), (15,24,24,36),
     (48,48,74,74,74,108,111,111,111,111,111,114), (159,159,222,222,333), 4, 2),
]
out['residual_pairs'] = {}
for name, w, y, wp, yp, expected_isos, expected_nstar in examples:
    a, b = System(w, y), System(wp, yp)
    isos = all_isos(a, b)
    assert len(isos) == expected_isos, (name, len(isos))
    num_nstar = 0
    failures = []
    for m in isos:
        im = {v:k for k,v in m.items()}
        x = frozenset(g for g in a.m if len(m[(g,)]) != 1)
        xp = frozenset(g for g in b.m if len(im[(g,)]) != 1)
        try:
            admissible(a, x)
            admissible(b, xp)
        except AssertionError:
            failures.append(dict(X=sorted(x), Xp=sorted(xp)))
            continue
        psi = {g:m[(g,)][0] for g in a.m-x}
        checked, _ = check_nstar(a, b, x, xp, psi)
        assert checked == m
        num_nstar += 1
    assert num_nstar == expected_nstar, (name, num_nstar)
    out['residual_pairs'][name] = dict(A=c['sizes'](a), B=c['sizes'](b),
                                      isomorphisms=len(isos), Nstar=num_nstar,
                                      rejected_canonical_sets=failures)

result = json.dumps(out, indent=2)
Path(__file__).with_name('audit_results.json').write_text(result + '\n')
print(result)
