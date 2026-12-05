import sys, math
sys.setrecursionlimit(100000)
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def run(K, mode):
    Ps=list(parts(K)); idx={p:i for i,p in enumerate(Ps)}
    cov=[set() for _ in Ps]
    for i,y in enumerate(Ps):
        l=list(y)
        for a in range(len(l)):
            for b in range(a+1,len(l)):
                z=tuple(sorted(l[:a]+l[a+1:b]+l[b+1:]+[l[a]+l[b]],reverse=True))
                cov[i].add(idx[z])
    order=sorted(range(len(Ps)), key=lambda i: len(Ps[i]))
    up=[0]*len(Ps)
    for i in order:
        u=1<<i
        for j in cov[i]: u|=up[j]
        up[i]=u
    mu=[0]*len(Ps); T=[0]*len(Ps)
    def bits(v):
        while v:
            lb=v&-v; yield lb.bit_length()-1; v^=lb
    for i in order:
        if len(Ps[i])==1: mu[i]=1; T[i]=1; continue
        strict=up[i]&~(1<<i)
        mu[i]=-sum(mu[j] for j in bits(strict))
        best=None
        cands=cov[i] if mode=='best' else [min(cov[i], key=lambda j: Ps[j])]  # mode 'first'
        for A in cands:
            if A==idx[(K,)]: continue
            surv=strict & ~up[A]
            t=sum(T[j] for j in bits(surv))
            if best is None or t<best: best=t
        if best is None: best=1  # only cover is top
        T[i]=best
    S=sum(abs(m) for m in mu); TT=sum(T)
    return S,TT,max(T)
for K in range(4,int(sys.argv[1])+1):
    S,TT,mT=run(K,'best')
    print(K,S,TT,round(math.log2(TT)/K,3),mT,flush=True)
