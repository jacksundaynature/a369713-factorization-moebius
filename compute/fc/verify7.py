import sys, itertools
from binrec import M
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def column_to(w):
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
    wi=idx[w]
    below=[i for i in range(len(Ps)) if (up[i]>>wi)&1]
    mask=0
    for i in below: mask|=1<<i
    mu={}
    for i in order:
        if not (mask>>i)&1: continue
        if i==wi: mu[i]=1; continue
        s=0; v=up[i]&mask&~(1<<i)
        while v:
            lb=v&-v; j=lb.bit_length()-1; s+=mu[j]; v^=lb
        mu[i]=-s
    return {Ps[i]:m for i,m in mu.items()}
bad=n=0
for v,a in [(7,2),(7,3),(8,2),(8,3),(9,2)]:
    w=tuple([v]*a); col=column_to(w); K=v*a
    for nu in itertools.combinations_with_replacement(range(2,v+1),a):
        nu=tuple(sorted(nu,reverse=True))
        x=tuple(list(nu)+[1]*(K-sum(nu)))
        br=col.get(x,0); rc=M(nu,v); n+=1
        if br!=rc: bad+=1; print("diff",v,nu,br,rc)
print("checked",n,"bad",bad)
