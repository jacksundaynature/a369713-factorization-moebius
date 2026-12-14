"""Target-block refinements, an order construction independent of split reachability."""
from split_correction import partitions,refs
from collections import Counter
import json,pathlib,time
rows=[]
for sh,path in [((3,2,2,2),'test_3_2_2_2.json'),((5,5),'test_5_5.json'),((4,2,2),'independent_4_2_2.json')]:
    start=time.monotonic();ps=sorted(partitions(sh),key=lambda p:(-len(p),p));idx={p:i for i,p in enumerate(ps)}
    ds=[sorted(idx[q] for q in refs(p) if p!=q) for p in ps];bad=[0,0];zero=[0,0];maxabs=0
    for v,d in enumerate(ds):
        mu={u:-1 for u in d}
        for u in reversed(d):
            val=mu[u];maxabs=max(maxabs,abs(val));s=(-1)**(len(ps[u])-len(ps[v]))*val
            bad[0]+=s<0;zero[0]+=not val
            if u==0:bad[1]+=s<0;zero[1]+=not val
            for h in ds[u]:mu[h]-=val
    row=dict(shape=sh,N=len(ps),pairs=sum(map(len,ds)),badA=bad[0],zeroA=zero[0],badB=bad[1],zeroB=zero[1],max_abs=maxabs,seconds=time.monotonic()-start)
    if pathlib.Path(path).exists():
        exp=json.loads(pathlib.Path(path).read_text())
        for k in ['N','pairs','badA','zeroA','badB','zeroB','max_abs']:assert row[k]==exp[k]
    rows.append(row);print(row,flush=True);pathlib.Path('independent_validation.json').write_text(json.dumps(rows,indent=2));partitions.cache_clear();refs.cache_clear()
