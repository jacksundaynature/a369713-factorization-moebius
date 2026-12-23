"""Read-only audit of author logs, source limits, and primitive census data."""
import ast
import io
import json
import pickle
import re
from pathlib import Path

root = Path('../../author')

def read(name):
    counts = {}; pairs = None; exceptions = None
    for line in (root/name).read_text().splitlines():
        if re.fullmatch(r'\d+ pairs',line): pairs = int(line.split()[0])
        elif line.startswith('exceptions '): exceptions = int(line.split()[1])
        else:
            m = re.fullmatch(r'(\d+) (\(.*\))',line)
            if m: counts[ast.literal_eval(m[2])] = int(m[1])
    return pairs, exceptions, counts

result = {}
for name in ('testX_C1.log','testX_1.log'):
    pairs, exceptions, counts = read(name)
    moves = [(k,v) for k,v in counts.items() if k[0] == 'moves']
    assert all(k[-1] == k[-3] for k,v in moves)
    assert exceptions == 0
    result[name] = {'pairs':pairs,'exceptions':exceptions,'moves':sum(v for k,v in moves),
        'rows':[(k[2],k[4],k[6],k[8],v) for k,v in moves],
        'edge_unit':counts.get(('closure','path','groups',1,1,'unit',True),0),
        'edge_nonunit':counts.get(('closure','path','groups',1,1,'unit',False),0),
        'square_unit':counts.get(('closure','cycle','groups',2,2,'unit',True),0),
        'square_nonunit':counts.get(('closure','cycle','groups',2,2,'unit',False),0)}

class PrimitivesOnly(pickle.Unpickler):
    def find_class(self,module,name):
        if module == 'builtins' and name in ('set','frozenset'):
            return {'set':set,'frozenset':frozenset}[name]
        raise ValueError('Nonprimitive pickle content blocked')

data = PrimitivesOnly(io.BytesIO(Path('../../../v27/census/stage2.pkl').read_bytes())).load()
comparisons = sum(v != ('gluing',) and v[0] != 0 for _,presentations,res in data for v in res.values())
assert comparisons == 482
assert result['testX_C1.log']['pairs'] == comparisons
assert result['testX_C1.log']['moves'] == 207
assert result['testX_1.log']['pairs'] == 14562
assert result['testX_1.log']['moves'] == 8186
result['census_input_comparisons'] = comparisons
result['combined_component_counts'] = {k:sum(result[n][k] for n in ('testX_C1.log','testX_1.log'))
    for k in ('edge_unit','edge_nonunit','square_unit','square_nonunit')}
assert result['combined_component_counts'] == dict(edge_unit=5529,edge_nonunit=19,square_unit=1837,square_nonunit=41)
Path('audit_results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
