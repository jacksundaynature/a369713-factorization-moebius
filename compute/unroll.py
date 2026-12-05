# Unrolled §19 at w=(k):  mu(nu,(k)) = sum_y G(nu,y) * (-Xt(y,(k))),
#   G(nu,nu)=1, G(nu,y) = - sum_{z: nu <mf z, z != (k), z < y ... } ; concretely G = signed count of chains
#   nu=y0 -> y1 -> ... -> ym=y with each step y_{i+1} > y_i merge-free over y_i and y_{i+1} != (k); sign (-1)^m.
#   Xt(y,w) = sum_{z in (y,w], z==w or z not merge-free over y} mu(z,w).
import sys
from functools import lru_cache
from muN import packs, parts_le, muN
def sym(t): return tuple(sorted(t,reverse=True))
k=int(sys.argv[1]); w=(k,)
els=[y for t in range(2,k+1) for y in parts_le(t,t)]
mu={y:muN(y,w) for y in els}
@lru_cache(None)
def merges(nu): return tuple({sym(nu[:i]+nu[i+1:j]+nu[j+1:]+(nu[i]+nu[j],)) for i in range(len(nu)) for j in range(i+1,len(nu))})
def mf(nu,z): return not any(packs(A,z) for A in merges(nu))
@lru_cache(None)
def up(nu): return tuple(z for z in els if z!=nu and packs(nu,z))
@lru_cache(None)
def Xt(nu): return sum(mu[z] for z in up(nu) if z==w or not mf(nu,z))
@lru_cache(None)
def MF(nu): return tuple(z for z in up(nu) if z!=w and mf(nu,z))
@lru_cache(None)
def unrolled(nu): return -Xt(nu) - sum(unrolled(z) for z in MF(nu))
# G(nu,y): signed chain counts
@lru_cache(None)
def Grow(nu):
    G={nu:1}
    # process in topological order (by size then fewer parts later)
    order=sorted(set([nu])|set(z for z in els if packs(nu,z) and z!=w), key=lambda y:(sum(y),-len(y)))
    for y in order:
        if y not in G: continue
        for z in MF(y): G[z]=G.get(z,0)-G[y]
    return G
bad=0; n=0; maxratio=0
for nu in els:
    if nu==w or sum(nu)>k: continue
    n+=1
    if unrolled(nu)!=mu[nu]: bad+=1; print('X',nu,unrolled(nu),mu[nu])
print('k',k,'checked',n,'bad',bad)
# check: mu(nu) = - sum_y G(nu,y) Xt(y); and the bound with |G|,|Xt|
for nu in [(2,2),(2,2,2),(3,2,2),(3,3,2,2),(3,2,2,2)]:
    G=Grow(nu); val=-sum(g*Xt(y) for y,g in G.items())
    absb=sum(abs(g*Xt(y)) for y,g in G.items())
    print(nu,'mu',mu[nu],'via G',val,'sum|G||Xt|',absb,'#y with G!=0',sum(1 for g in G.values() if g),'max|G|',max(abs(g) for g in G.values()))
