import sys, random
from vp import *
from t4 import free_pair_data
random.seed(int(sys.argv[1])); lam=eval(sys.argv[2]); trials=int(sys.argv[3])
n=len(lam); xi=n-1
def bottom(lam):
    out=[]
    for i,l in enumerate(lam): out+=[tuple(1 if j==i else 0 for j in range(n))]*l
    return out
best=(0,None); cnt=0; noC=0
for t in range(trials):
    W=bottom(lam)
    for _ in range(random.randint(0,5)):
        cand=[i for i,b in enumerate(W) if b[xi]==0]
        i,j=random.sample(cand,2)
        b=vadd(W[i],W[j]); W=[w for k,w in enumerate(W) if k not in (i,j)]+[b]
    k=random.randint(1,max(1,len(W)-3)); lab=[random.randrange(k) for _ in W]
    v=[]
    for g in range(k):
        bs=[W[i] for i in range(len(W)) if lab[i]==g]
        if bs:
            s=bs[0]
            for bb in bs[1:]: s=vadd(s,bb)
            v.append(s)
    v=norm(v); W=norm(W)
    ex=tuple(1 if j==xi else 0 for j in range(n)); ex2=tuple(2 if j==xi else 0 for j in range(n))
    if ex in v or ex2 in v or len(W)-len(v)<3: continue
    m0,A,Cc,r,mt=free_pair_data(W,v); cnt+=1
    sa=sum(abs(x) for x in A.values()); sc=sum(abs(x) for x in Cc.values())
    if sc==0: noC+=1
    if sa and sc/sa>best[0]: best=(sc/sa,(W,v,m0,sa,sc))
print(lam,'cases',cnt,'no C-terms',noC,'max |C|/|A|',best[0]); print(best[1])
