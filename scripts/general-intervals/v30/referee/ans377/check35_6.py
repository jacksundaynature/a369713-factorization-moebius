"""Distinguish an empty smallest unit system from absence of units."""
import importlib.util
import json
import sys
from pathlib import Path
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('referee', '../../../v29/referee/ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
A = c.Model((1, 1, 3), (5,))
B = c.Model((1, 1, 1, 3), (2, 4))
S, T = c.System(A, frozenset({(1, 1, 3)})), c.System(B, frozenset())
assert S.D == T.D and len(S.D) == 4
expected = [((1, 1),), ((1, 3),), ((1, 1), (1, 3))]
assert S.units == T.units == sorted(expected)
out = {'families': len(S.D), 'rewritten_source_units': S.units,
       'rewritten_target_units': T.units,
       'rewritten_map': 'identity', 'smallest_required_system': []}
Path('check35_6_results.json').write_text(json.dumps(out, indent=2) + '\n')
print(json.dumps(out, indent=2))
