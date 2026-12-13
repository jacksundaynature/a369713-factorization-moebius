"""In the RAO found by the backtracking search, list the rooted states whose atom order differs from
'F first, then the rest, each part in the default sorted order'."""
import sys, json, smodel
from collections import Counter
a = int(sys.argv[1])
cert = json.load(open('rao_cert_%d.json' % a))
def dec(e): return (tuple(tuple(b) for b in e[0]), e[1])
dev = []
for s in cert['states']:
    x = dec(s['x']); F = set(dec(t) for t in s['F']); o = [dec(t) for t in s['order']]
    default = sorted([t for t in o if t in F]) + sorted([t for t in o if t not in F])
    if o != default: dev.append((x, F, o, default))
print('a', a, 'states', len(cert['states']), 'deviating', len(dev))
kinds = Counter()
for x, F, o, d in dev[:40]:
    print(smodel.name(x), 'F=', sorted(smodel.name(t) for t in F), '\n    used   :', [smodel.name(t) for t in o], '\n    default:', [smodel.name(t) for t in d])
