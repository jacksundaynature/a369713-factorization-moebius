import sys
from collections import Counter
import bh
K=int(sys.argv[1]); maxb=int(sys.argv[2])
def tup(l): return tuple(sorted(l,reverse=True))
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def covers(y):
    l=list(y); s=set()
    for i in range(len(l)):
        for j in range(i+1,len(l)):
            s.add(tup(l[:i]+l[i+1:j]+l[j+1:]+[l[i]+l[j]]))
    return sorted(s)
def created(y,z): return list((Counter(z)-Counter(y)).elements())[0]
def label(y,z):
    s=created(y,z); rem=sorted((Counter(y)-Counter(z)).elements()); return (s,-rem[0],z)
top=(K,)
crit_total=0; noninc=0
for x in parts(K):
    if len(x)<3 or len(x)>maxb: continue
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
        if cov==set(interior):
            crit_total+=1
            s=[created(C[i],C[i+1]) for i in range(n)]
            if any(s[i+1]<s[i] for i in range(n-1)): noninc+=1
        earlier.append(set(C))
print(K,"possize_minpart","critical chains",crit_total,"with non-increasing created sizes",noninc)
