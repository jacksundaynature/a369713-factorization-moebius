"""Independent exhaustive reconstruction of the five census outlier pairs."""
import importlib.util
import json
import sys
import time
from pathlib import Path
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('referee', '../../../v29/referee/ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
rows = json.loads(Path('log_audit_results.json').read_text())['pairs_with_negative_maps']
out = []
start = time.monotonic()
for row in rows:
    A, B = (c.Model(*p) for p in row['W'])
    assert len(A.D) == len(B.D) == row['fam']
    maps = c.maps(A, B)
    assert len(maps) == row['isos']
    bad = [a for a in maps if c.nstar(A, B, a) is None]
    assert len(bad) == row['c']['none']
    SA = [c.System(A, X) for X in c.subsets(sorted(g for g in A.M if c.shape(g)))
          if c.admissible(A, X)]
    SB = [c.System(B, Y) for Y in c.subsets(sorted(g for g in B.M if c.shape(g)))
          if c.admissible(B, Y)]
    checks = 0
    for a in bad:
        for S in SA:
            for T in SB:
                b = {S.e[f]: T.e[a[f]] for f in A.D}
                assert c.necessary_unit_obstruction(S, T, b) is not None
                checks += 1
    data = {'rec': row['rec'], 'key': row['key'], 'families': row['fam'],
            'all_isomorphisms': len(maps), 'Nstar': len(maps)-len(bad),
            'non_R': len(bad), 'admissible_sets': [len(SA), len(SB)],
            'certified_unit_obstructions': checks}
    out.append(data)
    print(json.dumps(data), flush=True)
assert sum(row['non_R'] for row in out) == 10
Path('outlier_results.json').write_text(json.dumps(out, indent=2) + '\n')
print('PASS seconds', round(time.monotonic()-start, 3), flush=True)
