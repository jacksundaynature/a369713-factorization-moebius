"""Summarize supplied log lines, without rerunning the author's searches."""
import ast
import json
from collections import Counter
from pathlib import Path

base = Path('../../author')
summary = {}
for prefix in ('testR','testR2'):
    rows = []
    for seed in range(1,5):
        counts = {}
        for line in (base/f'{prefix}_{seed}.log').read_text().splitlines():
            first, _, rest = line.partition(' ')
            if first.isdigit():
                counts[rest] = int(first)
        rows.append(counts)
    totals = Counter()
    for r in rows:
        totals.update(r)
    summary[prefix] = {'per_run':rows,'totals':dict(totals)}

tot = summary['testR']['totals']
assert [tot[k] for k in ('N*','R','flip * single','UNEXPLAINED')] == [15427,1072,3468,272]
assert sum(tot[k] for k in ('N*','R','flip * single','UNEXPLAINED')) == 20239
t2 = summary['testR2']['totals']
assert t2['pairs'] == 10572 and t2['UNEXPLAINED'] == 292
assert t2["('uuu<->uu,uu for some u; u^5 a class; u^4 a class', True, True, True)"] == 280
assert t2["('uuu<->uu,uu for some u; u^5 a class; u^4 a class', False, False, False)"] == 12

f4 = Counter()
for name in ('testF4_C.log','testF4_L.log'):
    for line in (base/name).read_text().splitlines():
        first, _, rest = line.partition(' ')
        if first.isdigit() and rest.startswith('('):
            key = ast.literal_eval(rest)
            f4[key[6]] += int(first)
assert f4 == {True:33901,False:179}
summary['F4_equivalence_cases'] = dict(f4)
Path('audit_results.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
