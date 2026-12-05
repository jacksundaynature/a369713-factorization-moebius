# inv of created-size sequence of critical chains (independent of the merge tree: internal-node values = created sizes;
# ties = no inversion). Report max inv and max inv/r per k (all x |- k), with the attaining chain.
import sys
from collections import Counter
sys.setrecursionlimit(10000)
from bhmorse import chains, analyse
def newpart(u,v):
    cu=Counter(u); cv=Counter(v); return max(p for p in cv if cv[p]>cu[p])
def parts(n,m):
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
    mi=(-1,None); mr=(-1,None); hist=Counter(); ncrit=0
    for x in parts(k,k):
        if len(x)<2: continue
        for C in chains(x,k):
            cr,I,J=analyse(C)
            if not cr: continue
            ncrit+=1
            s=[newpart(C[i],C[i+1]) for i in range(len(C)-1)]
            inv=sum(1 for i in range(len(s)) for j in range(i+1,len(s)) if s[i]>s[j])
            r=len(s); hist[inv]+=1
            if inv>mi[0]: mi=(inv,(x,s,C))
            if r and inv/r>mr[0]: mr=(inv/r,(x,s,inv,r))
    print(k,'#crit',ncrit,'max inv',mi[0],mi[1][:2],'max inv/r %.3f'%mr[0],mr[1],'hist',dict(sorted(hist.items())),flush=True)
