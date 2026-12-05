import sys, collections
from collections import Counter
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from mu_ind import moebius
K=int(sys.argv[1]); maxb=int(sys.argv[2]); mode=sys.argv[3]
F,mu=moebius([K])
MU={tuple(sorted([v[0] for v in f],reverse=True)):m for f,m in zip(F,mu)}
def tup(l): return tuple(sorted(l,reverse=True))
def parts(n, m=None):
    if m is None: m=n
    if n==0: yield (); return
    for p in range(min(n,m),0,-1):
        for r in parts(n-p,p): yield (p,)+r
def chains_with_labels(x):
    out=[]
    def dfs(y, forest, path, labs):
        if len(y)==1: out.append((tuple(labs),tuple(path))); return
        l=list(y); seen=set()
        for i in range(len(l)):
            for j in range(i+1,len(l)):
                a,b=sorted([l[i],l[j]])
                z=tup(l[:i]+l[i+1:j]+l[j+1:]+[a+b])
                # canonical subtree choice
                cand=sorted(forest,key=repr)
                ta=next(t for t in cand if t[0]==a)
                f2=list(forest); f2.remove(ta)
                cand2=sorted(f2,key=repr)
                tb=next(t for t in cand2 if t[0]==b)
                f2.remove(tb)
                node=(a+b,tuple(sorted([ta[1],tb[1]],key=repr)))
                key=(z,repr(node))
                if key in seen: continue
                seen.add(key)
                if mode=='tree': lab=(-(a+b), repr(node[1]), z)
                else: lab=(-(a+b), z)
                dfs(z, f2+[node], path+[z], labs+[lab])
    dfs(x,[(v,v) for v in x],[x],[])
    out.sort()
    # distinct chains as element sequences: keep first occurrence (lex-earliest labels)
    seenc=set(); res=[]
    for labs,p in out:
        if p in seenc: continue
        seenc.add(p); res.append(p)
    return res
def critical(chains):
    n=len(chains[0])-1; interior=list(range(1,n)); earlier=[]; crit=collections.Counter()
    for C in chains:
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
        if cov==set(interior): crit[len(J)-1]+=1
        earlier.append(set(C))
    return crit
tot=0; ok=0; sumc=0; summ=0
for x in parts(K):
    if len(x)<3 or len(x)>maxb: continue
    ch=chains_with_labels(x)
    cr=critical(ch)
    eu=sum(((-1)**d)*c for d,c in cr.items())
    tot+=1; ok+= (eu==MU[x]); sumc+=sum(cr.values()); summ+=abs(MU[x])
print(K,mode,"intervals",tot,"euler ok",ok,"sum crit",sumc,"sum|mu|",summ)
