"""名の分からない香だけの組香: 起こりうる答えの集合 F(c) ⊂ Π_n の形を調べる(全数)。"""
from kumiko_core import *
import itertools, sys

def leq(p,q):  # p finer than q
    blockof={}
    for j,b in enumerate(q):
        for x in b: blockof[x]=j
    return all(len({blockof[x] for x in b})==1 for b in p)

def typ(p): return tuple(sorted((len(b) for b in p),reverse=True))

def analyze(caps,n):
    caps=tuple(sorted(caps,reverse=True))
    P=[canon_partition(p) for p in set_partitions(range(n))]
    F=[p for p in P if fits(typ(p),caps)]
    Fs=set(F)
    down=all(q in Fs for p in F for q in P if leq(q,p))
    up=all(q in Fs for p in F for q in P if leq(p,q))
    conv=all(r in Fs for p in F for q in F if leq(p,q) for r in P if leq(p,r) and leq(r,q))
    return len(F),down,up,conv

bad=[]
for n in range(1,7):
    for k in range(1,n+2):
        for caps in itertools.combinations_with_replacement(range(1,n+1),k):
            if sum(caps)<n: continue
            res=analyze(caps,n)
            if not res[3]: bad.append((n,caps,res))
    print("n",n,"done; nonconvex so far",len(bad)); sys.stdout.flush()
for b in bad[:20]: print(b)
