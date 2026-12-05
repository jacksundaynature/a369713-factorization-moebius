# Test: S_merge(nu,k) := sum_{y in [nu,(k)), some single merge of nu packs into y} mu_N(y,(k)) == 0 ?
import sys
from muN import packs, parts_le, muN
from functools import lru_cache
def sym(t): return tuple(sorted(t,reverse=True))
@lru_cache(None)
def m(y,k): return muN(y,(k,))
k=int(sys.argv[1]); w=(k,)
zero=[];nonzero=[]
for s in range(4,k-1):
    for nu in parts_le(s,s):
        if len(nu)<2: continue
        merges={sym(nu[:i]+nu[i+1:j]+nu[j+1:]+(nu[i]+nu[j],)) for i in range(len(nu)) for j in range(i+1,len(nu))}
        tot=0
        for t in range(s,k+1):
            for y in parts_le(t,t):
                if y!=w and packs(nu,y) and any(packs(A,y) for A in merges): tot+=m(y,k)
        (zero if tot==0 else nonzero).append((nu,tot))
print('k',k,'zero',len(zero),'nonzero',len(nonzero))
print('not -1:',[(nu,t) for nu,t in zero+nonzero if t!=-1])
