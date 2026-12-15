# restricted (C): compare non-singleton coatom intervals only with V_{lam-e_i}
import sys
from collections import Counter
from coatom_rv import *
lo,hi=int(sys.argv[1]),int(sys.argv[2])
for N in range(lo,hi+1):
    st=Counter(); ex=[]
    for lam in shapes(N):
        d=len(lam)
        if d<2: continue
        nus=set(tuple(sorted([x for x in (lam[:i]+(lam[i]-1,)+lam[i+1:]) if x],reverse=True)) for i in range(d))
        Ws=[(nu,V_rv(nu)) for nu in nus]
        for a,b in coatoms(lam):
            if min(sum(a),sum(b))<2: continue
            rv=interval_rv(a,b)
            for nu,w in Ws:
                key=(rv[1]!=w[1], rv[N-3]!=w[N-3])
                st[key]+=1
                if key==(False,False): ex.append((lam,a,b,nu, rv[N-3], rv[1]))
    print(N,dict(st)); 
    for e in ex[:12]: print("   both equal:",e)
