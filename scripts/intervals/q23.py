# Q2/Q3: lower intervals [0,x] for all x in V_lambda, |lambda|<=MAXN
import sys, time, pickle
from vposet import *
from itertools import permutations, product
from collections import Counter, defaultdict
from math import prod
MAXN=int(sys.argv[1]); t0=time.time()
def meet(a,b): return sum(min(p,q) for p,q in zip(a,b))
def shape(v): return tuple(sorted((c for c in v if c),reverse=True))
Vsize={}
def vsize(mu):
    if mu not in Vsize: Vsize[mu]=len(build_up(bottom_of(mu))) if mu else 1
    return Vsize[mu]
def canon_blocks(blocks):
    """canonical form of a multiset of vectors under column permutation (drop zero cols)"""
    d=len(blocks[0]); cols=[i for i in range(d) if any(b[i] for b in blocks)]
    blocks=[tuple(b[i] for i in cols) for b in blocks]; d=len(cols)
    # column signature for pruning
    sig=[tuple(sorted(b[i] for b in blocks)) for i in range(d)]
    groups=defaultdict(list)
    for i in range(d): groups[sig[i]].append(i)
    keys=sorted(groups)
    best=None
    for perms in product(*[permutations(groups[k]) for k in keys]):
        order=[i for p in perms for i in p]
        f=tuple(sorted(tuple(b[i] for i in order) for b in blocks))
        if best is None or f<best: best=f
    return best
def explain(x):
    blocks=[b for b in x if sum(b)>=2]
    n=len(blocks); parent=list(range(n))
    def find(i):
        while parent[i]!=i: i=parent[i]
        return i
    prod_ok=True
    for i in range(n):
        for j in range(i+1,n):
            if meet(blocks[i],blocks[j])>=2:
                prod_ok=False; parent[find(i)]=find(j)
    comps=defaultdict(list)
    for i in range(n): comps[find(i)].append(blocks[i])
    factors=[]
    for c in comps.values():
        if len(c)==1:
            s=shape(c[0])
            if s==(1,1): factors.append(('V',(2,)))
            elif s==(2,1): factors+= [('V',(2,)),('V',(2,))]
            else: factors.append(('V',s))
        else:
            factors.append(('C',canon_blocks(c)))
    return prod_ok, tuple(sorted(factors)), [list(c) for c in comps.values()]
stats=Counter(); reps={}; compsize_ok=Counter()
for n in range(1,MAXN+1):
  for lam in partitions(n):
    up=build_up(bottom_of(lam)); dn=down_covers(up)
    for x in up:
        ok,key,comps=explain(x)
        D=lower_interval(x,dn)
        pexp=prod(vsize(shape(b)) for b in x)
        stats[(ok, len(D)==pexp)]+=1
        # component product size check
        csz=1
        for c in comps:
            if len(c)==1: csz*=vsize(shape(c[0]))
            else:
                cu=build_up(bottom_of_blocks:=None) if False else None
        if key not in reps: reps[key]=(lam,x,len(D))
print('product criterion vs count:',stats)
print('distinct explanations',len(reps),'time',time.time()-t0)
pickle.dump(reps,open(f'reps{MAXN}.pkl','wb'))
