import sys, collections
from wsum import bumps
def run(nu,K):
    W=collections.defaultdict(int); W[nu]=1; s0=sum(nu)
    lay=collections.defaultdict(set); lay[s0].add(nu); mx=collections.defaultdict(int)
    for s in range(s0,K+1):
        for y in lay[s]:
            w=W[y]
            if w==0: continue
            mx[s-s0]=max(mx[s-s0],abs(w))
            if K-s<=1: continue
            for z in bumps(y,K): W[z]-=w; lay[sum(z)].add(z)
    return dict(mx)
K=int(sys.argv[1])
for nu in [(2,)*4,(3,3,2,2),(4,3,2),(5,4,3,2),(3,2),(2,2,2,2,2,2,2,2)]:
    print(nu,run(nu,K))
