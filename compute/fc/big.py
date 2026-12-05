import sys
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def mu_xw(x,w):
    K=sum(w); Ps=list(parts(K)); idx={p:i for i,p in enumerate(Ps)}
    cov=[set() for _ in Ps]
    for i,y in enumerate(Ps):
        l=list(y)
        for a in range(len(l)):
            for b in range(a+1,len(l)):
                cov[i].add(idx[tuple(sorted(l[:a]+l[a+1:b]+l[b+1:]+[l[a]+l[b]],reverse=True))])
    order=sorted(range(len(Ps)), key=lambda i: len(Ps[i]))
    up=[0]*len(Ps)
    for i in order:
        u=1<<i
        for j in cov[i]: u|=up[j]
        up[i]=u
    wi=idx[w]; xi=idx[x]
    inI=[ (up[xi]>>i)&1 and (up[i]>>wi)&1 for i in range(len(Ps))]
    mask=0
    for i in range(len(Ps)):
        if inI[i]: mask|=1<<i
    mu={}
    for i in order:   # fewer parts first = higher
        if not inI[i]: continue
        if i==wi: mu[i]=1; continue
        s=0; v=up[i]&mask&~(1<<i)
        while v:
            lb=v&-v; j=lb.bit_length()-1; s+=mu[j]; v^=lb
        mu[i]=-s
    return mu[xi]
a=int(sys.argv[1]); v=int(sys.argv[2])
x=tuple([2]*a+[1]*((v-2)*a)); w=tuple([v]*a)
print(a,v,mu_xw(x,w))
