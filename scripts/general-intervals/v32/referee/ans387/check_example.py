"""Check Y.4 against the independently computed ANS-386 data."""
import sys
sys.dont_write_bytecode = True
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / 'ans386'))
from independent import canon, partitions, load
from collections import Counter
import pickle
import json
import time

tick = time.monotonic()
a, b = load('A'), load('B')
with (Path(__file__).resolve().parent.parent / 'ans386' / 'alpha.pkl').open('rb') as stream:
    alpha = pickle.load(stream)

def group(*xs):
    return canon(xs)

x, y, z, t = 96, 48, 198, 324
u, v, p, q = 69, 225, 192, 12
G = group(x,x,x,x,y)
H = canon([group(z,z), group(z,z,z,t)])
X = {group(u,u,u), group(u,u,u,v)}
expand = {group(u,u,u): [group(u,u)] * 2,
          group(u,u,u,v): [group(u,u), group(u,u,v)]}
def e(f):
    return canon(h for g in f for h in expand.get(g, [g]))

ar = [e(a['R1']), e(a['R0'])]
br = [b['R1'], b['R0']]

def subgroup(g, h):
    return not (Counter(g) - Counter(h))

def groups(rs):
    return {g for R in rs for c in R for P in partitions(c) for g in P if len(g) >= 2}

source_groups = groups(ar)
target_groups = groups(br)
excluded_a = {group(x,x,x), group(x,x,x,y), group(x,x,x,x), G}
excluded_b = {group(z,z,z), group(z,z,z,t)}
ka, kb = source_groups - excluded_a, target_groups - excluded_b
psi = {}
def insert(g, h):
    g,h = canon(g),canon(h)
    assert g not in psi or psi[g] == h, (g,h,psi.get(g))
    psi[g] = h

for s,d in [([x,x],[z,z]), ([x,y],[z,t]), ([x,x,y],[z,z,t]),
            ([u,u],[p,p]), ([u,v],[p,q]), ([u,u,v],[p,p,q])]:
    insert(s,d)

renames = [
 ((69,66,102),(192,68,206)), ((69,184,257),(192,5,250)),
 ((69,95,182),(192,85,292)), ((225,301,88),(192,97,170)),
 ((221,5,403),(12,47,212)), ((136,113,116),(56,152,176)),
 ((96,48,221),(198,324,47)), ((96,66,184),(198,68,5)),
 ((96,5,136),(198,212,56)), ((96,113,301),(198,152,97)),
 ((95,403,116),(198,85,176)), ((102,257,182,88),(206,250,292,170))]
for s,d in renames:
    rho = dict(zip(s,d))
    for P in partitions(canon(s)):
        for g in P:
            if len(g) >= 2:
                insert(g, [rho[w] for w in g])
assert set(psi) == ka
assert set(psi.values()) == kb and len(psi) == len(kb)

def lower_one(g):
    return {canon(h for h in P if len(h)>=2) for P in partitions(g)}

packing_families = 0
for g,h in psi.items():
    src = lower_one(g)
    assert all(set(f) <= ka for f in src)
    mapped = {canon(psi[d] for d in f) for f in src}
    assert mapped == lower_one(h), (g,h)
    packing_families += len(src)

assert all(c.count(x) <= 1 for c in ar[0] if c != G)
assert all(c.count(x) <= 2 for c in ar[1])
assert sum(c.count(x) == 2 for c in ar[1]) <= 1
assert all(c.count(z) <= 1 for c in Counter(br[0]) - Counter(H))
assert not (set(H) & set(br[1]))
assert all(c.count(z) <= 2 for c in br[1])
assert sum(c.count(z) == 2 for c in br[1]) <= 1

# Check admissibility directly on the two complete realization lists.
all_families = set(a['families'])
for g in X:
    for R in [a['R1'],a['R0']]:
        for c in R:
            if subgroup(g,c):
                assert c in X and (c == g or (g == group(u,u,u) and c == group(u,u,u,v)))
        if g in R:
            rest = list(R)
            rest.remove(g)
            assert all(c.count(u) <= 1 for c in rest)
    eps = canon(a['gi'][h] for h in expand[g])
    assert eps not in all_families
assert group(u,u,u) in X

def fam(*gs):
    return canon(canon(g) for g in gs)
rows = [(fam(),fam()), (fam('xx'),fam('zz')), (fam('xxx'),fam('zz','zz')),
        (fam('xxy'),fam('zzt')), (fam('xx','xx'),fam('zzz')),
        (fam('xx','xxy'),fam('zzzt')), (fam('xxxy'),fam('zz','zzt')),
        (fam('xxxx'),fam('zz','zzz')), (fam('xxxxy'),fam('zz','zzzt'))]
rho_a, rho_b = {'x':x,'y':y}, {'z':z,'t':t}
local = {canon(canon(rho_a[w] for w in g) for g in f):
         canon(canon(rho_b[w] for w in g) for g in h) for f,h in rows}
special_ids = {a['gi'][g] for g in source_groups if subgroup(g,G) and g.count(x)>=2}
local_ids = {canon(a['gi'][g] for g in f):canon(b['gi'][g] for g in h) for f,h in local.items()}
psi_ids = {a['gi'][g]:b['gi'][h] for g,h in psi.items()}
exp_ids = {a['gi'][g]:canon(a['gi'][h] for h in hs) for g,hs in expand.items()}
for f in a['families']:
    rewritten = canon(j for i in f for j in exp_ids.get(i, (i,)))
    ki = canon(i for i in rewritten if i in special_ids)
    out = canon(local_ids[ki] + tuple(psi_ids[i] for i in rewritten if i not in special_ids))
    assert out == alpha[f], f

assert len(a['families']) == len(b['families']) == len(alpha) == 515623
assert len(set(alpha.values())) == 515623
assert set(alpha.values()) == set(b['families'])
for side,d in [('A',a),('B',b)]:
    log = json.loads((Path(__file__).resolve().parent.parent / 'ans386' / f'equivalence_{side}.log').read_text().splitlines()[0])
    collision = log['equivalence_collisions']
    tops = {canon(d['gi'][g] for g in d[R]) for R in ['R1','R0']}
    assert len(collision) == 1 and {tuple(f) for f in collision[0]} == tops

print(json.dumps(dict(status='PASS',rewritten_groups=[len(source_groups),len(target_groups)],
    kernel_groups=[len(ka),len(kb)],kernel_lower_families_checked=packing_families,
    original_families_compared=len(alpha),L1_L2_and_target_conditions=True,
    admissibility=True,agrees_with_ANS386_map_everywhere=True,
    reused_equivalence_logs_have_only_top_collision=True,
    elapsed_seconds=round(time.monotonic()-tick,3)),indent=2))
