"""Count chains by length to audit the Burnside correction without Euler cancellation."""
from split_correction import refs,le,lifts,tau
import json,pathlib

def counts(ps):
    ps=sorted(ps,key=lambda p:(-len(p),p));dp=[];out=[]
    for j,p in enumerate(ps):
        a=[1]
        for i in range(j):
            if le(ps[i],p):
                while len(a)<len(dp[i])+1:a.append(0)
                for k,x in enumerate(dp[i]):a[k+1]+=x
        dp.append(a)
        while len(out)<len(a):out.append(0)
        for k,x in enumerate(a):out[k]+=x
    return out
rows=json.loads(pathlib.Path('split_corrections.json').read_text())
for row,k in zip(rows,[1,2,3]):
    u=tuple(map(tuple,row['u']));v=tuple(map(tuple,row['v']));ps=[p for p in refs(v) if p not in [u,v] and le(u,p)];sp=set().union(*(lifts(p,k) for p in ps));fix={p for p in sp if tau(p)==p}
    cq,cx,cf=counts(ps),counts(sp),counts(fix);L=max(map(len,[cq,cx,cf]));cq+=[0]*(L-len(cq));cx+=[0]*(L-len(cx));cf+=[0]*(L-len(cf))
    delta=[]
    for q,x,f in zip(cq,cx,cf):
        assert (x+f)%2==0
        delta.append((x+f)//2-q)
    assert min(delta)>=0
    assert sum((-1)**(i+1)*n for i,n in enumerate(delta))==row['correction']
    row['chains_Q']=cq;row['chains_split']=cx;row['chains_fixed']=cf;row['excess_chain_orbits']=delta
    print(row['name'],delta,flush=True);le.cache_clear();refs.cache_clear()
pathlib.Path('correction_chain_counts.json').write_text(json.dumps(rows,indent=2))
