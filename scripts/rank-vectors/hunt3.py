"""Two multisets with the same sum and the same products of a+1, (a+1)(a+2)/2 and floor(a/2)+1 (0 = no part).
Candidates come from an additive 64-bit hash and are confirmed exactly. Needs numpy and about 2 GB."""
import numpy as np, random, sys
from math import prod
random.seed(1); W={}
def w(t):
    if t not in W: W[t]=random.getrandbits(64)
    return W[t]
def fac(n):
    r={};p=2
    while n>1:
        while n%p==0: r[p]=r.get(p,0)+1; n//=p
        p+=1
    return r
def h(a):
    s=a*w('s')
    for j,v in enumerate((a+1,(a+1)*(a+2)//2,a//2+1)):
        for p,e in fac(v).items(): s+=e*w((j,p))
    return s%2**64
key=lambda m:(sum(m),prod(a+1 for a in m),prod((a+1)*(a+2)//2 for a in m),prod(a//2+1 for a in m))
def combos(M,r):
    H=np.array([h(a) for a in range(M+1)],dtype=np.uint64)
    idx=np.arange(M+1,dtype=np.uint8)[:,None]; hs=H.copy()
    for _ in range(r-1):
        L=idx[:,-1].astype(np.int64); rep=L+1
        base=np.repeat(np.arange(len(L)),rep)
        st=np.cumsum(rep)-rep; nxt=(np.arange(rep.sum())-np.repeat(st,rep))
        hs=hs[base]+H[nxt]; idx=np.concatenate([idx[base],nxt[:,None].astype(np.uint8)],axis=1)
    return idx,hs
best=[]
for r,M in ((4,120),(5,62),(6,40),(7,28)):
    idx,hs=combos(M,r); o=np.argsort(hs,kind='stable'); s=hs[o]; e=np.nonzero(s[1:]==s[:-1])[0]
    f=set()
    for i in e:
        a=[int(x) for x in idx[o[i]]]; b=[int(x) for x in idx[o[i+1]]]
        if key(a)==key(b):
            for x in list(a):
                if x in b: a.remove(x); b.remove(x)
            f.add((sum(a),tuple(a),tuple(b)))
    f=sorted(f); best+=f; print('size',r,'parts <=',M,'multisets',len(hs),'solutions',len(f),f[:4],flush=True)
    del idx,hs,o,s
print('smallest',sorted(set(best))[:5])
