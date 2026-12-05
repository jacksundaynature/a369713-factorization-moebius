import sys, itertools, numpy as np
from middle import packs_mid
def growth(a,G):
    # states: sorted positions with min 0, gaps <= G
    states=[]
    def gen(prefix):
        if len(prefix)==a: states.append(tuple(prefix)); return
        for g in range(G+1): gen(prefix+[prefix[-1]+g])
    gen([0])
    idx={s:i for i,s in enumerate(states)}
    N=len(states); A=np.zeros((N,N)); B=np.zeros((N,N))
    from collections import Counter
    for s in states:
        c=Counter(s); keys=sorted(c)
        for xs in itertools.product(*[range(c[p]+1) for p in keys]):
            if not any(xs): continue
            y=[]
            for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
            ys=tuple(sorted(y))
            if packs_mid(tuple(sorted(s,reverse=True)), tuple(sorted(ys,reverse=True))): continue
            m=ys[0]; t=tuple(p-m for p in ys)
            if max(t[i+1]-t[i] for i in range(a-1)) > G if a>1 else False: continue
            if t not in idx: continue
            (B if m==1 else A)[idx[t],idx[s]] += -1
    M=np.linalg.solve(np.eye(N)-A, B)
    ev=np.linalg.eigvals(M)
    return max(abs(ev)), N
a=int(sys.argv[1])
for G in range(1,int(sys.argv[2])+1):
    r,N=growth(a,G); print(a,G,N,round(r,5),flush=True)
