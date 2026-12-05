import sys, itertools
from math import factorial, gcd
from functools import reduce
from collections import Counter
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
def mob(n):
    r=1; p=2; m=n
    while p*p<=m:
        if m%p==0:
            m//=p
            if m%p==0: return 0
            r=-r
        p+=1
    if m>1: r=-r
    return r
def lie(alpha):
    n=sum(alpha); g=reduce(gcd,alpha); s=0
    for d in range(1,g+1):
        if g%d: continue
        t=factorial(n//d)
        for a in alpha: t//=factorial(a//d)
        s+=mob(d)*((-1)**(n+n//d))*t
    return s//n
def setparts(items):
    if not items: yield []; return
    first=items[0]
    for rest in setparts(items[1:]):
        for i in range(len(rest)):
            yield rest[:i]+[[first]+rest[i]]+rest[i+1:]
        yield [[first]]+rest
def coincidence_free(x):
    # map multiset-partitions (blocks as sorted multisets) -> multiset of sums; injective?
    seen={}
    for sp in setparts(list(x)):
        key=tuple(sorted(tuple(sorted(b)) for b in sp))
        sums=tuple(sorted(sum(b) for b in sp))
        if sums in seen and seen[sums]!=key: return False
        seen[sums]=key
    return True
K=int(sys.argv[1])
F,mu=moebius([K])
tot=eq=0; bad=[]
for f,m in zip(F,mu):
    p=sorted([v[0] for v in f],reverse=True)
    if 1 in p or len(p)>8: continue
    if not coincidence_free(p): continue
    tot+=1
    D=abs(lie(list(Counter(p).values())))
    if abs(m)==D: eq+=1
    elif len(bad)<5: bad.append((p,m,D))
print(K,"coincidence-free ones-free x (<=8 parts)",tot,"|mu|==Dsup",eq,bad)
