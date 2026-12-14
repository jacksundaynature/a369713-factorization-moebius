"""Replay archival positive and negative recursive-order certificates.
The posets and every order comparison are reconstructed from grouping.
Run from the paper folder without Python -O.
"""
import json
from pathlib import Path
from check_definitions import bottom,interval,packs,canon

if not __debug__: raise SystemExit('Assertions must be enabled')
ROOT=Path(__file__).resolve().parents[1]

def verify(path):
    data=json.loads(path.read_text());shape=tuple(data['shape'])
    ps=[canon(map(tuple,p)) for p in data['partitions']]
    actual=interval(bottom(shape),(shape,))
    assert len(set(ps))==len(ps) and set(actual)==set(ps)
    dual=data['dual'];up=[];cov=[]
    for i,p in enumerate(ps):
        row={j for j,q in enumerate(ps) if packs(q,p)} if dual else {j for j,q in enumerate(ps) if packs(p,q)}
        up.append(row)
        cov.append({j for j in row if abs(len(ps[j])-len(p))==1})
        packs.cache_clear()
    root=data.get('negative_root',0)
    assert ps[root]==(canon([(1,1,1),(2,2,2)]) if 'obstruction' in path.name else ((shape,) if dual else bottom(shape)))
    def union(ids):
        return set().union(*(up[z] for z in ids))
    if data['status']=='yes':
        records={}
        for r in data['certificate']:
            key=(r['x'],frozenset(r['first']));assert key not in records
            records[key]=r['order']
        assert (root,frozenset()) in records
        for (x,first),order in records.items():
            assert first<=cov[x] and len(order)==len(cov[x]) and set(order)==cov[x]
            assert set(order[:len(first)])==first
            earlier=set()
            for a in order:
                forced=cov[a]&earlier
                assert up[a]&earlier<=union(forced)
                assert (a,frozenset(forced)) in records
                earlier.update(up[a])
        return {'status':'yes','records':len(records),'elements':len(ps)}
    assert data['status']=='no'
    records={}
    for r in data['negative_certificate']:
        key=(r['x'],frozenset(r['first']));assert key not in records
        records[key]={frozenset(s) for s in r['dead_prefixes']}
    assert (root,frozenset()) in records
    for (x,first),dead in records.items():
        atoms=frozenset(cov[x]);assert first<=atoms
        assert frozenset() in dead and atoms not in dead
        for selected in dead:
            assert selected<=atoms
            earlier=union(selected)
            eligible=(first-selected) if first-selected else atoms-selected
            for a in eligible:
                forced=cov[a]&earlier
                if not up[a]&earlier<=union(forced):continue
                if (a,frozenset(forced)) in records:continue
                assert selected|{a} in dead
    return {'status':'no','states':len(records),'prefixes':sum(map(len,records.values())),
            'interval_elements':len(up[root])}

results={}
for p in sorted((ROOT/'certificates').glob('archival_rao_*.json')):
    results[p.name]=verify(p);print('PASS',p.name,results[p.name],flush=True)
(ROOT/'recursive_replay.json').write_text(json.dumps(results,indent=2)+'\n')
