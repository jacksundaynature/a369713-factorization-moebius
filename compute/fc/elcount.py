import sys, functools
from math import factorial
from collections import Counter
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1])
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f],reverse=True)):m for f,m in zip(F,mu)}
def ordc(p):
    c=Counter(p); r=factorial(len(p))
    for v in c.values(): r//=factorial(v)
    return r
def tup(l): return tuple(sorted(l,reverse=True))
@functools.lru_cache(None)
def inc(y,last):
    # number of maximal merge chains from y to top with labels (new part size) strictly increasing > last
    if len(y)==1: return 1
    tot=0; l=list(y); seen=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s=l[i]+l[j]; z=tup(l[:i]+l[i+1:j]+l[j+1:]+[s])
            key=(z,s)
            if key in seen: continue
            seen.add(key)
            if s>last: tot+=inc(z,s)
    return tot
@functools.lru_cache(None)
def dec(y,last):
    if len(y)==1: return 1
    tot=0; l=list(y); seen=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s=l[i]+l[j]; z=tup(l[:i]+l[i+1:j]+l[j+1:]+[s])
            key=(z,s)
            if key in seen: continue
            seen.add(key)
            if s<last: tot+=dec(z,s)
    return tot
viol_inc=viol_dec=0; n=0; worst=[]
for x,m in MU.items():
    if x.count(1)>0: continue
    n+=1
    a=inc(x,0); d=dec(x,10**9)
    if abs(m)>a: viol_inc+=1
    if abs(m)>d: viol_dec+=1
print(K,"ones-free",n,"|mu|>#inc",viol_inc,"|mu|>#dec",viol_dec)
va=0; tot_inc=0; S=0; maxinc=0
for x,m in MU.items():
    a=inc(x,0); tot_inc+=a; S+=abs(m); maxinc=max(maxinc,a)
    if abs(m)>a: va+=1
import math
print(K,"ALL x: |mu|>#inc",va,"sum#inc",tot_inc,"S",S,"log2(sum#inc)/k",round(math.log2(tot_inc)/K,3),"max#inc",maxinc)
