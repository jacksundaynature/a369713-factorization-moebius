import itertools,json,sys,time,random
from functools import lru_cache
from a_posets import bits

def enumerate_partitions(total):
    vectors=sorted(v for v in itertools.product(*(range(x+1) for x in total)) if any(v))
    @lru_cache(None)
    def rec(left,start):
        if not any(left):return ((),)
        ans=[]
        for j in range(start,len(vectors)):
            v=vectors[j]
            if all(a<=b for a,b in zip(v,left)):
                ans.extend((v,)+s for s in rec(tuple(b-a for a,b in zip(v,left)),j))
        return tuple(ans)
    return set(rec(tuple(total),0))

def packs(src,target):
    @lru_cache(None)
    def rec(source,bins):
        if not source:return not bins
        v=source[-1]
        for t in set(bins):
            if all(a<=b for a,b in zip(v,t)):
                rest=tuple(b-a for a,b in zip(v,t)); tmp=list(bins);tmp.remove(t)
                if any(rest):tmp.append(rest)
                if rec(source[:-1],tuple(sorted(tmp))):return True
        return False
    return rec(tuple(sorted(src,key=lambda v:(sum(v),v))),tuple(sorted(target)))

def check(key):
    t=time.monotonic();data=json.load(open('a_poset_'+key+'.json'));ps=[tuple(tuple(v) for v in p) for p in data['states']];up=list(map(int,data['up']));down=list(map(int,data['down']));a=int(data['active']);shape=data['result']['shape']
    assert set(ps)==enumerate_partitions(shape)
    count=0
    for i,p in enumerate(ps):
        for j,q in enumerate(ps):
            if len(p)<=len(q):continue
            assert packs(p,q)==bool((up[i]>>j)&1),(p,q)
            count+=1
    active=((1<<len(ps))-1)^1^(1<<(len(ps)-1))
    for i,j,d in data['result']['deleted']:
        assert (active>>i)&1 and (active>>j)&1
        if d=='down':assert ((down[i]&active)&~(down[j]|1<<j))==0 and (down[i]>>j)&1
        else:assert ((up[i]&active)&~(up[j]|1<<j))==0 and (up[i]>>j)&1
        active^=1<<i
    assert active==a
    mu=[0]*len(ps);mu[0]=1
    for j in range(1,len(ps)):mu[j]=-sum(mu[i] for i in bits(down[j]))
    f=data['result']['fvector'];assert mu[-1]==-1+sum((-1)**i*x for i,x in enumerate(f))
    if len(shape)==3:
        cert=json.load(open('a_pi1_'+key+'.json'));known=set(tuple(x) for x in cert['tree']);parent={x:x for x in bits(active)}
        def root(x):
            while parent[x]!=x:x=parent[x]
            return x
        for i,j in cert['tree']:
            assert (up[i]>>j)&1
            u,v=root(i),root(j);assert u!=v;parent[u]=v
        assert len({root(x) for x in parent})==1
        for edge,tr in cert['relations']:
            i,j,k=tr;assert (up[i]>>j)&1 and (up[j]>>k)&1
            es={(i,j),(i,k),(j,k)}; e=tuple(edge);assert es-known=={e};known.add(e)
        assert known=={(i,j) for i in bits(active) for j in bits(up[i]&active)}
    fil=json.load(open('a_homology_filtered_'+key+'.json'))
    try:
        plain=json.load(open('a_plain_'+key+'.json'));assert plain['homology']==fil['homology']
    except FileNotFoundError:pass
    out=dict(shape=shape,packing_pairs=count,moebius=mu[-1],seconds=time.monotonic()-t,passed=True)
    print(json.dumps(out),flush=True);return out

if __name__=='__main__':
    out=[check(k) for k in sys.argv[1:]];json.dump(out,open('a_verification.json','w'))
