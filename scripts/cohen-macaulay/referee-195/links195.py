from graph195 import *

rows=[]
for m in (2,3,4):
    units=[tuple(int(i==j) for j in range(m)) for i in range(m)]
    x=m-1
    configurations=[]
    for i in range(m-1):configurations.append(('atom',[(x,i)]))
    for i in range(m-1):
        for j in range(i+1,m-1):configurations.append(('off_diagonal',[(x,i),(x,j)]))
    for kind,merges in configurations:
        W=[u for u in units for _ in range(2)]
        for i,j in merges:
            W.remove(units[i]);W.remove(units[j]);W.append(tuple(a+b for a,b in zip(units[i],units[j])))
        W=tuple(sorted(W));types={w:i for i,w in enumerate(sorted(set(W)))}; count=0
        for v,info in fibres(W).items():
            if not any(b[x]==2 for b in v):continue
            orbits={tuple(sorted(tuple(sorted(types[W[i]] for i in bits(B))) for B in pi)) for pi in info['partitions']}
            assert len(orbits)==1,(m,W,v,orbits)
            count+=1
        rows.append({'m':m,'kind':kind,'merges':merges,'together_upper_fibres':count})
out={'configurations':rows,'total':sum(r['together_upper_fibres'] for r in rows)}
(ROOT/'links_results.json').write_text(json.dumps(out,indent=2));print(out)
