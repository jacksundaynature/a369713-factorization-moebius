import sys, collections, itertools, math
C=5.22
def bumps(nu,K):
    c=collections.Counter(nu); keys=sorted(c); out=[]
    for xs in itertools.product(*[range(c[p]+1) for p in keys]):
        if not any(xs): continue
        b=[p for p,x in zip(keys,xs) if x]
        if any(p+1 in b for p in b): continue
        y=[]
        for p,x in zip(keys,xs): y+=[p+1]*x+[p]*(c[p]-x)
        y=tuple(sorted(y,reverse=True))
        if sum(y)<=K: out.append(y)
    return out
def run(nu,K):
    W=collections.defaultdict(int); W[nu]=1; s0=sum(nu)
    lay=collections.defaultdict(set); lay[s0].add(nu)
    tot=0.0; pmax=0.0; cnt=0
    for s in range(s0,K+1):
        for y in lay[s]:
            w=W[y]
            if w==0: continue
            cnt+=1; r=abs(w)/C**(s-s0); tot+=r; pmax=max(pmax,r)
            if K-s<=1: continue
            for z in bumps(y,K): W[z]-=w; lay[sum(z)].add(z)
    return tot,pmax,cnt
K=0
if __name__=="__main__":
  K=int(sys.argv[1])
for l in (range(1,9) if K else []):
    for name,nu in [("2^l",(2,)*l),("3^l",(3,)*l),("stair",tuple(range(l+1,1,-1)))]:
        if sum(nu)>K-2: continue
        t,p,c=run(nu,K); print(l,name,"sum %.3g pmax %.3g states %d  sum^(1/l) %.3f"%(t,p,c,t**(1/l)))
