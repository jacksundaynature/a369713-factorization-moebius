from doubling import *
import random

def parts(n,cap=None):
    if n==0:yield ();return
    for a in range(min(n,cap or n),0,-1):
        for p in parts(n-a,a):yield (a,)+p

def labelled_set_partitions(n):
    def rec(i,bs):
        if i==n:yield tuple(tuple(b) for b in bs);return
        for j in range(len(bs)):
            bs[j].append(i);yield from rec(i+1,bs);bs[j].pop()
        bs.append([i]);yield from rec(i+1,bs);bs.pop()
    yield from rec(0,[])
def independent_elements(shape):
    labels=[i for i,n in enumerate(shape) for _ in range(n)];out=set()
    for pp in labelled_set_partitions(len(labels)):
        out.add(canon(tuple(sum(labels[j]==i for j in b) for i in range(len(shape))) for b in pp))
    return out

def leq_pack(p,q):
    p=sorted(p,key=sum,reverse=True)
    @lru_cache(None)
    def go(k,capacities):
        if k==len(p):return not any(any(v) for v in capacities)
        b=p[k]
        for i,c in enumerate(capacities):
            if i and c==capacities[i-1]:continue
            if all(x<=y for x,y in zip(b,c)):
                res=tuple(y-x for x,y in zip(b,c))
                if go(k+1,canon(capacities[:i]+capacities[i+1:]+(res,))):return True
        return False
    return go(0,canon(q))

out={'cases':0,'ordered_pairs':0,'raw_cells':0,'shapes':[]}
for m in range(1,5):
    for mu in parts(m):
        for sh in (mu+(2,),mu+(1,1)):
            P=Poset(bottom(sh));assert set(P.p)==independent_elements(sh)
            for i,p in enumerate(P.p):
                for j,q in enumerate(P.p):assert bool(P.up[i]>>j&1)==leq_pack(p,q);out['ordered_pairs']+=1
            if sh[-2:]==(1,1):tau=[P.idx[canon(b[:-2]+(b[-1],b[-2]) for b in p)] for p in P.p]
            else:tau=None
            h=homology(P,tau=tau,reduce=False);hb=homology(P,tau=tau);assert h['H']==hb['H'];out['raw_cells']+=h['cells'];out['cases']+=1
        out['shapes'].append(mu)
# Compare all target integral results with every supplied prime by UCT.
D=json.load(open('betti.json  # Krstic data file, Zenodo 10.5281/zenodo.24662811'))
rows=[json.loads(l) for l in open('small.jsonl')]+[json.load(open('four_two.json')),json.load(open('triple.json'))]
checks=0
for r in rows:
    key=','.join(map(str,sorted(r['mu']+[2],reverse=True)));ref=D[key];H={int(d):v for d,v in r['Z']['H'].items()}
    assert r['mobius']==ref['mu'] and r['target_N']==ref['poset_size']
    for p,bb in ref['betti'].items():
        p=int(p)
        for j,b in enumerate(bb):
            d=j-1;f,t=H.get(d,(0,[]));tm=H.get(d-1,(0,[]))[1]
            assert b==f+sum(ti%p==0 for ti in t+tm)
        checks+=1
out['krstic_shape_comparisons']=len(rows);out['krstic_prime_comparisons']=checks
print(json.dumps(out));open('validation.json','w').write(json.dumps(out))
