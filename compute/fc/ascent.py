import sys, functools, math
from collections import Counter
from math import factorial
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f],reverse=True)):m for f,m in zip(F,mu)}
def tup(l): return tuple(sorted(l,reverse=True))
@functools.lru_cache(None)
def covers(y):
    l=list(y); s=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]))
    return tuple(sorted(s))
def label(y,z):
    s=list((Counter(z)-Counter(y)).elements())[0]; return (-s,z)
@functools.lru_cache(None)
def skippable(p,c,n):
    # exists z != c with p<z<n (covers) and label(p,z)<label(p,c)
    lc=label(p,c)
    for z in covers(p):
        if z!=c and n in covers(z) and label(p,z)<lc: return True
    return False
top=(K,)
@functools.lru_cache(None)
def count(p,c):
    # chains continuing from c (with predecessor p) to top, all interior elements skippable
    if c==top: return 1
    tot=0
    for n in covers(c):
        if skippable(p,c,n): tot+=count(c,n)
    return tot
def ordc(p):
    cc=Counter(p); r=factorial(len(p))
    for v in cc.values(): r//=factorial(v)
    return r
worst=0; viol=0; n=0; summ=0; sumc=0; violmu=0; bad=[]
for x,m in MU.items():
    if len(x)<2: continue
    if '--ones' not in sys.argv and x.count(1)>1: continue
    c=sum(count(x,z) for z in covers(x)) if len(x)>2 else (1 if len(x)==2 else 0)
    n+=1; o=ordc(x); worst=max(worst,c/o); viol+= c>o; sumc+=c; summ+=abs(m)
    if abs(m)>c:
        violmu+=1
        if len(bad)<3: bad.append((x,m,c))
print(K,"x tested",n,"#ascent>ord:",viol,"max ratio",round(worst,3),"|mu|>#ascent:",violmu,bad,"sum asc",sumc,"sum|mu|",summ)
