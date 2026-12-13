"""Cross-check the matrix engine and the combinatorial definitions."""
import collections, hashlib, itertools, json, random
from pathlib import Path
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
from check import Poset, canon, detach, marked, atom_set, smith_sparse

ROOT=Path(__file__).resolve().parent
rng=random.Random(184)
for trial in range(300):
    nr=rng.randrange(1,9); nc=rng.randrange(1,9)
    a=[[rng.randrange(-4,5) if rng.random()<0.5 else 0 for _ in range(nc)] for _ in range(nr)]
    columns=[{i:a[i][j] for i in range(nr) if a[i][j]} for j in range(nc)]
    actual=smith_sparse(columns,nr)
    S=smith_normal_form(Matrix(a),domain=ZZ)
    ds=[abs(int(S[i,i])) for i in range(min(nr,nc)) if S[i,i]]
    assert actual==(len(ds),[d for d in ds if d>1]),(a,actual,ds)

def occurrence_partitions(n):
    blocks=[]
    def rec(i):
        if i==n:
            yield tuple(tuple(b) for b in blocks); return
        for b in blocks:
            b.append(i)
            yield from rec(i+1)
            b.pop()
        blocks.append([i])
        yield from rec(i+1)
        blocks.pop()
    yield from rec(0)

stats=collections.Counter()
for name in ['shapes','collisions']:
    records=json.loads((ROOT/(name+'.json')).read_text())
    for record in records:
        W=canon(tuple(b) for b in record['W']); P=Poset(W)
        by_grouping={canon(tuple(sum(W[j][t] for j in b) for t in range(len(W[0])))
                           for b in part) for part in occurrence_partitions(len(W))}
        assert by_grouping==set(P.p)
        stats['posets_grouping_crosscheck']+=1
        w=marked(W)
        detached=[P.index[detach(p,w)] for p in P.p]
        for i in range(len(P.p)):
            assert detached[i]==i or i in P.up[detached[i]]
            assert detached[detached[i]]==detached[i]
            for j in P.up[i]:
                assert detached[i]==detached[j] or detached[j] in P.up[detached[i]]
                stats['detachment_comparisons']+=1
        if len(W)>=3:
            atoms={P.index[a] for a in atom_set(W)}
            assert {i for i in range(1,len(P.p)) if detached[i]==0}==atoms
            D=set(range(1,len(P.p)-1))-atoms; q=detached[-1]
            assert q in D
            for i in D:
                assert detached[i] in D
                assert detached[i]==q or q in P.up[detached[i]]
        if 'matching' in record:
            stats['matching_cases']+=1
            stats['matching_faces']+=record['matching']['faces_including_empty']
        stats[name+'_cases']+=1

intervals=json.loads((ROOT/'intervals.json').read_text())
stats['intervals']=len(intervals)
assert stats['shapes_cases']==30 and stats['collisions_cases']==27
collision_sizes={r['elements'] for r in json.loads((ROOT/'collisions.json').read_text())}
assert len(collision_sizes)>=20
stats['collision_distinct_cardinalities']=len(collision_sizes)
assert stats['matching_cases']==33 and stats['matching_faces']==50867
assert stats['intervals']==862
stats['random_smith_comparisons']=300
torsion=json.loads((ROOT/'44.json').read_text())
assert torsion['H']=={'4':{'free':0,'torsion':[2]},'5':{'free':8,'torsion':[]}}
suspended=json.loads((ROOT/'suspended44.json').read_text())
assert suspended['H']=={'5':{'free':0,'torsion':[2]},'6':{'free':8,'torsion':[]}}
stats['additional_rank8_torsion_interval']=1
result={'checks':dict(stats),'interval_rank_counts':dict(collections.Counter(len(r['u'])-len(r['v']) for r in intervals)),
        'sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in ROOT.glob('*.py')}}
(ROOT/'verification.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result,indent=2))
