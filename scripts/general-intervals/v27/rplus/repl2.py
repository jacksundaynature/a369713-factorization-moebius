"""move (ii) of paper.md Definition 5.1 (replacement at a separated group G=u^k v^eps, k in {3,4}).
repl(P) lists the pairs (W',y') obtained from P by one replacement with (C1)-(C3) checked."""
from collections import Counter
from lib import *
def typeG(g,u,v,G):
    return contains(G,g) and g!=T((u,v)) and Counter(g)[u]>=2
def separated(P,G,u,v,k):
    W2=T(list(P.W)+[u]);b=sum(G);y2=list(P.y);y2.remove(b);y2=T(y2+[2*u,b-u])
    if any(G not in R or any(Counter(C)[u]>1 for C in R if C!=G) for R in P.R): return None      # (C1)
    tg=lambda M:[g for g in M if typeG(g,u,v,G)];oth=lambda M:{sum(g) for g in M if not typeG(g,u,v,G)}
    if any(sum(g) in oth(P.M) for g in tg(P.M)): return None                                             # (C2)
    try: Q=Diag(W2,y2)
    except NotFaithful: return None
    H=[T((u,u)),T([u]*(k-1)+([v] if v else []))]
    for R in Q.R:
        r=list(R)
        for h in H:
            if h not in r: return None
            r.remove(h)
        if any(Counter(C)[u]>1 for C in r): return None
    if any(sum(g) in oth(Q.M) for g in tg(Q.M)): return None                                             # (C3)
    return Q
def repl(P):
    out=[];com=set.intersection(*[set(R) for R in P.R])
    for G in com:
        c=Counter(G)
        for u,k in c.items():
            rest=[x for x in G if x!=u]
            if k in (3,4) and len(rest)<=1:
                Q=separated(P,G,u,rest[0] if rest else None,k)
                if Q: out.append((G,Q))
    return out
