import sys, itertools
from vp import *
from t4 import free_pair_data
# shape (k, 2^m): coords a, x1..xm ; W = random normal-ish: take bottom 0^ and a few random merges not touching last colour
def blocks_bottom(lam):
    n=len(lam); out=[]
    for i,l in enumerate(lam):
        out += [tuple(1 if j==i else 0 for j in range(n))]*l
    return out
import random
random.seed(int(sys.argv[1]))
lam=eval(sys.argv[2]); trials=int(sys.argv[3])
n=len(lam); xi=n-1
cnt=0; viol=0; idfail=0; domfail=0
for t in range(trials):
    W=blocks_bottom(lam)
    # random merges among blocks not containing last colour
    for _ in range(random.randint(0,4)):
        cand=[i for i,b in enumerate(W) if b[xi]==0]
        if len(cand)<2: break
        i,j=random.sample(cand,2)
        b=vadd(W[i],W[j]); W=[w for k,w in enumerate(W) if k not in (i,j)]+[b]
    # random v: random grouping of W
    k=random.randint(1,max(1,len(W)-3))
    lab=[random.randrange(k) for _ in W]
    v=[]
    for g in range(k):
        bs=[W[i] for i in range(len(W)) if lab[i]==g]
        if bs:
            s=bs[0]
            for bb in bs[1:]: s=vadd(s,bb)
            v.append(s)
    v=norm(v); W=norm(W)
    # skip cases handled by R2: x singleton in v, or x^2 block alone
    ex=tuple(1 if j==xi else 0 for j in range(n))
    ex2=tuple(2 if j==xi else 0 for j in range(n))
    if ex in v or ex2 in v: continue
    r=len(W)-len(v)
    if r<3: continue
    m0,A,Cc,r,mt=free_pair_data(W,v)
    cnt+=1
    lhs=m0; rhs=-sum(A.values())-sum(Cc.values())
    if lhs!=rhs: idfail+=1; print('IDFAIL',W,v,lhs,rhs)
    s=1 if r%2==0 else -1
    if s*m0<0: viol+=1
print('cases',cnt,'identity failures',idfail,'sign violations',viol)
