import sys
from collections import Counter
import bh
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1]); maxb=int(sys.argv[2])
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f],reverse=True)):m for f,m in zip(F,mu)}
def tup(l): return tuple(sorted(l,reverse=True))
def covers(y):
    l=list(y); s=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]))
    return sorted(s)
def label(y,z):
    s=list((Counter(z)-Counter(y)).elements())[0]; return (-s,z)
top=(K,)
agree=dis=0; nonsingle=0
for x in MU:
    if len(x)<3 or len(x)>maxb: continue
    if '--ones' not in sys.argv and 1 in x: continue
    ch=bh.maximal_chains(x,top,covers,label)
    n=len(ch[0])-1; interior=list(range(1,n)); earlier=[]
    for C in ch:
        skipped=[]
        for a in interior:
            for b in range(a,n):
                rest=set(C[:a])|set(C[b+1:])
                if any(rest<=E for E in earlier): skipped.append((a,b))
        msi=[I for I in skipped if not any(J!=I and J[0]>=I[0] and J[1]<=I[1] for J in skipped)]
        J=[]; cur=sorted(msi); cov=set()
        while cur:
            cur.sort(); f=cur[0]; J.append(f); cov|=set(range(f[0],f[1]+1))
            new=[(max(I[0],f[1]+1),I[1]) for I in cur[1:] if max(I[0],f[1]+1)<=I[1]]
            cur=[I for I in set(new) if not any(K2!=I and K2[0]>=I[0] and K2[1]<=I[1] for K2 in new)]
        crit = cov==set(interior)
        # singleton skippable at every interior position (diamond test)
        allsing=all((i,i) in skipped for i in interior)
        if crit and any(I[0]!=I[1] for I in J): nonsingle+=1
        if crit==allsing: agree+=1
        else: dis+=1
        earlier.append(set(C))
print(K,"chains agree",agree,"disagree",dis,"critical with non-singleton J",nonsingle)
