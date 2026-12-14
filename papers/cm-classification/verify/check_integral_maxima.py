"""Replay the archival referee engine on every odd-positive interval.
Requires SymPy for residual Smith forms; not part of the dependency-free core.
The archived engine is reused, so this is a fresh run, not a new implementation.
"""
import json,time
from pathlib import Path
import archive_integral as a
from archive_morse import morse_homology

if not __debug__: raise SystemExit('Assertions must be enabled')
ROOT=Path(__file__).resolve().parents[1]
results=[]
for shape,count in [((4,4),1808),((4,2,2),5946),((8,3),19377)]:
    start=time.perf_counter();label='_'.join(map(str,shape))
    lines=[json.loads(s) for s in (ROOT/'certificates'/('integral_'+label+'.jsonl')).read_text().splitlines()]
    expected={(r['u'],r['v']):r for r in lines}
    assert len(expected)==len(lines)==count
    P=a.Poset(shape);cache={};visited=set();bad=0
    for u in range(P.n):
        for v in a.bits(P.up[u]):
            visited.add((u,v));r=expected[u,v];dim=len(P.p[u])-len(P.p[v])-2
            assert r['dimension']==dim
            mask=P.reduce(P.up[u]&P.down[v])
            if mask not in cache:cache[mask]=morse_homology(P,mask)
            h=cache[mask];assert h['groups']==r['homology']
            assert h['euler']==r['mu']==P.mobius(u,v)
            lower={k:g for k,g in h['groups'].items() if int(k)<dim}
            for g in lower.values():
                assert g['free']==0 and all(t>0 and (t & (t-1))==0 for t in g['torsion'])
            bad+=bool(lower)
        if u%100==0:print('progress',shape,u,len(visited),flush=True)
    assert visited==set(expected)
    result={'shape':shape,'elements':P.n,'intervals':len(visited),
            'torsion_intervals':bad,'seconds':time.perf_counter()-start}
    results.append(result);print('PASS integral maxima',result,flush=True)
(ROOT/'integral_maxima_replay.json').write_text(json.dumps(results,indent=2)+'\n')
