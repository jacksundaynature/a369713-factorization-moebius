import sys
from collections import Counter
from coatom_rv import *
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for N in range(lo,hi+1):
    Vs=[(nu,V_rv(nu)) for nu in shapes(N-1)]
    fromtop=Counter(); frombot=Counter(); lowset=Counter()
    for lam in shapes(N):
        if len(lam)<2: continue
        for a,b in coatoms(lam):
            if min(sum(a),sum(b))<2: continue
            rv=interval_rv(a,b)
            for nu,w in Vs:
                d=[k for k in range(N-1) if rv[k]!=w[k]]
                frombot[d[0]]+=1; fromtop[N-2-d[-1]]+=1
                # is it distinguished by ranks {1} or corank {1,2}?
                lowset[(rv[1]!=w[1], rv[N-3]!=w[N-3], rv[N-4]!=w[N-4], rv[2]!=w[2])]+=1
    print(N,"first diff rank from bottom",dict(frombot),"corank from top",dict(fromtop))
    print("  (atoms differ, corank1 differ, corank2 differ):",dict(lowset))
