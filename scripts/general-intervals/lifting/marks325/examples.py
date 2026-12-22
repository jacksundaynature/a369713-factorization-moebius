"""Independent numeric realizations, family cover certificates, and obstructions."""
from audit import *
from itertools import permutations

def subtract(a,b):
    c=Counter(a);c.subtract(b)
    return None if any(v<0 for v in c.values()) else tuple(sorted(c.elements()))

@lru_cache(None)
def submultisets(w):
    c=Counter(w);ks=sorted(c)
    return tuple(tuple(x for x,n in zip(ks,ns) for _ in range(n)) for ns in product(*(range(c[x]+1) for x in ks)))

@lru_cache(None)
def realizations(w,y):
    if not y: return ((),) if not w else ()
    out=set()
    for g in submultisets(w):
        if len(g)<2 or sum(g)!=y[0]: continue
        for f in realizations(subtract(w,g),y[1:]):out.add(tuple(sorted((g,)+f)))
    return tuple(sorted(out))

def numeric(w,y):
    w=tuple(sorted(w));y=tuple(sorted(y));rs=realizations(w,y)
    ds=set(rs);stack=list(rs)
    while stack:
        for f in split_family(stack.pop()):
            if f not in ds:ds.add(f);stack.append(f)
    fib=defaultdict(list)
    for f in ds:
        cs=tuple(sorted(v for g in f for v in g))
        fib[tuple(sorted(subtract(w,cs)+tuple(map(sum,f))))].append(f)
        assert all(sum(g) not in w for g in f)
    fs=tuple(sorted(tuple(sorted(ff)) for ff in fib.values() if len(ff)>1 and set(ff)!=set(rs)))
    return build((tuple(Counter(w).values()),rs,fs))

def family(k):
    p=numeric((1,5)+(3,)*(2*k+3),(6,)*(k+1)+(9,))
    assert len(p['t'][1])==2
    lookup={f:p['q'][i] for i,f in enumerate(p['ds'])}
    def ix(gs):return lookup[tuple(sorted(gs))]
    aa=(3,3);ccc=(3,3,3);v=(1,3,5)
    A=[ix([aa]*j) for j in range(k+2)]
    H=[ix([ccc]+[aa]*j) for j in range(k+1)]
    B=[[ix([b]+[aa]*j) for j in range(k+2)] for b in ((1,3),(3,5),(1,5))]
    V=[ix([v]+[aa]*j) for j in range(k+2)]
    assert len(set(A+H+sum(B,[])+V))==len(p['lo'])==6*k+11
    for j,a in enumerate(A):assert p['lo'][a]==({A[j-1]} if j else set())
    for j,h in enumerate(H):assert p['lo'][h]=={A[j+1]}|({H[j-1]} if j else set())
    for bs in B:
        for j,b in enumerate(bs):assert p['lo'][b]=={A[j]}|({bs[j-1]} if j else set())
    for j,vv in enumerate(V):assert p['lo'][vv]=={bs[j] for bs in B}|({V[j-1],H[j-1]} if j else set())
    assert p['marks']=={V[1]:B[2][0]}
    for perm in permutations(range(3)):
        f=list(range(len(p['lo'])))
        for i in range(3):
            for j in range(k+2):f[B[i][j]]=B[perm[i]][j]
        assert isauto(p,f)
    return p

def main():
    out=[]
    for k in range(7):
        p=family(k);autos=list(maps(p,p))
        out.append({'k':k,'rank':k+3,'elements':len(p['lo']),'D':len(p['ds']),'autos':len(autos),'minimum_nonmark_support':min(sum(i!=j for i,j in enumerate(f)) for f in autos if not good(p,f))})
    # Product of two F_0 factors, as nonnegative vectors encoded in base 100.
    w=(1,3,3,3,5)+(100,300,300,300,500)
    y=(6,9,600,900)
    p=numeric(w,y)
    assert len(p['lo'])==121 and len(p['marks'])==2
    ats=[f for f in maps(p,p)]; assert len(ats)==72
    mark_orbit={tuple(sorted((f[v],f[a]) for v,a in p['marks'].items())) for f in ats}
    assert len(mark_orbit)==9
    result={'family':out,'two_factor_product':{'rank':6,'elements':121,'automorphisms':len(ats),'mark_system_orbit':len(mark_orbit)}}
    with open('out/examples.json','w') as f:json.dump(result,f,indent=2)
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
