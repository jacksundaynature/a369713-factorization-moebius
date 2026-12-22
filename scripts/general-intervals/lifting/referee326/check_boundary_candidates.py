from verify_u import *

def candidates(R,a,b):
    ats=tuple(((u,v),) for u,v in combinations_with_replacement(sorted(set(content(R))),2))
    W=Counter(content(R));out=[]
    for F in successors(a,ats):
        C=Counter(content(F))
        if any(C[k]>W[k] for k in C):continue
        delta=len(content(R))-len(content(F))
        if delta>2 or b not in lc(F):continue
        out.append((F,delta,F in ideal(R)))
    return sorted(out)

jobs=[
 ('N7 pairs','ab ab ac ac ac','ab ac ac','ab ab ac'),
 ('N8 inverse','aaa ab ab ab','aaa ab','aa ab ab'),
 ('N9 l>=2','aaa aaa ab ab','aaa aaa','aa aaa ab'),
 ('N9 inverse','aaa aaa bbb','aaa aaa','aa aaa bb'),
 ('N9 l=1 i>=3','aaa aaa aaa ab','aa aaa aaa','aa aa aaa ab'),
 ('N9 i=2 fixed','aaa aaa ab','aa aaa','aa aa ab'),
 ('N9 i=2 swapped','aaa aaa ab','aa aaa','aaa ab'),
 ('N9 disjoint l=1','aaa aaa bc','aa aaa','aa aa bc'),
]
for label,Rs,as_,bs in jobs:
    R,a,b=map(parse,(Rs,as_,bs));cc=candidates(R,a,b)
    print(json.dumps({'case':label,'R':Rs,'a':as_,'b':bs,'delta_a':len(content(R))-len(content(a)),'candidates':cc}),flush=True)
    for F,d,below in cc:
        if not below:
            assert d==2
            remaining=Counter(content(R));remaining.subtract(content(F));p=tuple(v for v,n in remaining.items() for _ in range(n))
            assert len(p)==2
            # Base 100 gives a faithful evaluation of these bounded formal sums.
            val={'a':1,'b':100,'c':10000}
            sig=lambda g:sum(val[v] for v in g)
            assert sorted(map(sig,F+(tuple(sorted(p)),)))!=sorted(map(sig,R))
