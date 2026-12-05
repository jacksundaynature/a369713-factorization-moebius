import sys
from functools import lru_cache
from muN import packs, parts_le, muN
def sym(t): return tuple(sorted(t,reverse=True))
for k in map(int,sys.argv[1:]):
    w=(k,); els=[y for t in range(2,k+1) for y in parts_le(t,t)]
    mu={y:muN(y,w) for y in els}
    mX=(0,None); mM=(0,None)
    for nu in els:
        if len(nu)<2 or sum(nu)>k-2: continue
        merges={sym(nu[:i]+nu[i+1:j]+nu[j+1:]+(nu[i]+nu[j],)) for i in range(len(nu)) for j in range(i+1,len(nu))}
        X=sum(mu[y] for y in els if packs(nu,y) and any(packs(A,y) for A in merges))
        if abs(X)>mX[0]: mX=(abs(X),nu)
        if abs(mu[nu])>mM[0]: mM=(abs(mu[nu]),nu)
    print(k,'max|X|',mX,'max|mu|',mM,flush=True)
