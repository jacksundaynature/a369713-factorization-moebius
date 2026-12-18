from attack import partitions, raw, Counter, counter_le
from itertools import product

A=(1,1);B=(1,1,1);C=(1,1,1,1);V=(1,9)
D=(1,1,9);E=(1,1,1,9);F=(1,1,1,1,9)
def fam(*gs):return tuple(sorted(gs))

def transform(f,k):
    private=fam(*(g for g in f if g!=V));bridge=f.count(V)
    rules={fam(B):fam(A,A),fam(E):fam(A,D)} if k==3 else {
        fam(B):fam(A,A),fam(A,A):fam(B),fam(C):fam(A,B),
        fam(E):fam(A,D),fam(A,D):fam(E),fam(F):fam(A,E)}
    return fam(*(rules.get(private,private)+(V,)*bridge))

def ideal(gs):return {fam(*(g for p in ps for g in p if len(g)>1)) for ps in product(*(partitions(g) for g in gs))}

def pack(f,g):
    capacities=[Counter(x) for x in g]
    f=sorted(f,key=len,reverse=True)
    def rec(i):
        if i==len(f):return True
        a=Counter(f[i]);seen=set()
        for j,c in enumerate(capacities):
            key=tuple(sorted(c.items()))
            if key in seen:continue
            seen.add(key)
            if counter_le(a,c):
                capacities[j]=c-a
                if rec(i+1):capacities[j]=c;return True
                capacities[j]=c
        return False
    return rec(0)

def main():
    for k in (3,4):
        for eps in (0,1):
            g=(1,)*k+((9,) if eps else ());h=(1,)*(k-1)+((9,) if eps else ())
            x=ideal((g,));y=ideal((A,h));mp={f:transform(f,k) for f in x}
            assert set(mp.values())==y and len(x)==len(y)
            checks=0
            for f in x:
                for ff in x:
                    assert pack(f,ff)==pack(mp[f],mp[ff]);checks+=1
            equiv=0
            if eps:
                for f in x:
                    fp=fam(*(f+(V,)))
                    if fp in x:
                        assert mp[fp]==fam(*(mp[f]+(V,)));equiv+=1
                assert all((V in f)==(V in mp[f]) for f in x)
            print('k',k,'epsilon',eps,'elements',len(x),'ordered_pair_checks',checks,'bridge_checks',equiv,'PASS')
if __name__=='__main__':main()
