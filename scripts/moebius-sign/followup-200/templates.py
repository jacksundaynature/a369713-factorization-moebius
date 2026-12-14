"""Exact counts of matching-source templates, modulo permutations of doubled colours."""
import itertools,math,json,pathlib

def polynomial(kappa):
    vectors=list(itertools.product(*(range(x+1) for x in kappa)));zero=(0,)*len(kappa);K=sum(kappa)
    dp={(zero,0):1}
    for c in vectors:
        if not any(c):continue
        h=(math.prod(x+1 for x in c)+int(all(x%2==0 for x in c)))//2
        nxt={}
        for (b,t),val in dp.items():
            limit=min((k-x)//y for k,x,y in zip(kappa,b,c) if y)
            for j in range(limit+1):
                dest=tuple(x+j*y for x,y in zip(b,c))
                # j copies of content c split into pure blocks and decorated pairs.
                for a in range(j+1):
                    key=dest,t+a;nxt[key]=nxt.get(key,0)+val*math.comb(h+a-1,a)
        dp=nxt
    return [dp.get((kappa,t),0) for t in range(K+1)]
rows=[]
for k in [(3,),(4,),(7,),(6,4),(5,4,3),(4,4,4),(5,4,4)]:
    p=polynomial(k);row=dict(core=k,coefficients=p,total=sum(p),stabilizes_at=sum(k));rows.append(row);print(row,flush=True)
assert rows[0]['coefficients']==[3,6,3,1]
pathlib.Path('template_counts.json').write_text(json.dumps(rows,indent=2))
