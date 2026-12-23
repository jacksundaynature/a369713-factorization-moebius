"""Search for a pair with property L in which w=sigma(g) is forced by V. Letters w,p,q,b,c,d,e,f,h + fillers.
Core: s1=2w is forced by bc=s1, wb=s3, wc=s4, de=s3, fh=s4, df=s1, eh=s1."""
import random,sys,time,itertools
from fractions import Fraction as F
from math import lcm
from collections import Counter,defaultdict
HI=200
def rref(rows,n):
    piv={}
    for r in rows:
        r=[F(x) for x in r]
        for i in range(n):
            if r[i] and i in piv:
                c=r[i];r=[a-c*b for a,b in zip(r,piv[i])]
        l=next((i for i in range(n) if r[i]),None)
        if l is None: continue
        r=[a/r[l] for a in r]
        for k in piv:
            if piv[k][l]:
                c=piv[k][l];piv[k]=[a-c*b for a,b in zip(piv[k],r)]
        piv[l]=r
    return piv
def solve(parts,n,rng,tries=6):
    """parts: realizations as lists (index = entry of y) of tuples of letters 0..n-1; integer generic positive values"""
    import numpy as np
    from scipy.optimize import linprog
    rows=[]
    for R in parts[1:]:
        for a,b in zip(parts[0],R):
            v=[0]*n
            for x in a: v[x]+=1
            for x in b: v[x]-=1
            rows.append(v)
    piv=rref(rows,n);free=[i for i in range(n) if i not in piv]
    E=[[0]*len(free) for _ in range(n)]
    for j,f in enumerate(free):
        E[f][j]=1
        for i in piv: E[i][j]=-piv[i][f]
    if len({tuple(e) for e in E})<n: return None,None
    A=-np.array(E,float);pts=[]
    for _ in range(tries):
        r=linprog([rng.uniform(-1,1) for _ in free],A_ub=np.vstack([A,-A]),b_ub=[-1]*n+[HI]*n,bounds=[(None,None)]*len(free),method="highs")
        if r.status!=0: return None,None
        pts.append(r.x)
    w=[rng.random() for _ in pts];x=sum(a*b for a,b in zip(w,pts))/sum(w)
    x=[F(round(v*10007),10007) for v in x]
    val=[sum(a*b for a,b in zip(e,x)) for e in E]
    if min(val)<=0: return None,None
    D=1
    for v in val: D=lcm(D,v.denominator)
    val=[int(v*D) for v in val]
    return (val,len(free)) if len(set(val))==n else (None,None)
def all_real(val,y):
    """all realizations of y by distinct letters: sets of masks"""
    n=len(val);S=[0]*(1<<n);by=defaultdict(list);ys=set(y)
    for m in range(1,1<<n):
        l=m&-m;S[m]=S[m^l]+val[l.bit_length()-1]
        if S[m] in ys: by[(S[m],l)].append(m)
    out=[];full=(1<<n)-1;need=Counter(y)
    def rec(m,cur):
        if m==full: out.append(tuple(cur));return
        l=(~m)&(m+1)
        for s in list(need):
            if need[s]:
                for c in by[(s,l)]:
                    if not c&m:
                        need[s]-=1;rec(m|c,cur+[c]);need[s]+=1
    rec(0,[]);return out,S
def quick(val,real,S):
    """structural necessary condition for L: no singleton class, and sigma(g)=w only inside a class g+{w}"""
    n=len(val);W={v:1<<i for i,v in enumerate(val)}
    for R in real:
        for c in R:
            if c&(c-1)==0: return False
            s=(c-1)&c
            while s:
                if s&(s-1) and S[s] in W and c!=s|W[S[s]]: return False
                s=(s-1)&c
    return True
def subfam(c,memo={}):
    if c in memo: return memo[c]
    if c&(c-1)==0: return [()]          # includes c=0
    l=c&-c;r=c^l;out=list(subfam(r));s=r
    while s:
        out+=[(l|s,)+f for f in subfam(r^s)];s=(s-1)&r
    memo[c]=out;return out
def fullL(val,real,S,lim=3*10**6):
    seen={};tot=0
    for R in real:
        per=[subfam(c) for c in R]
        k=1
        for p in per:k*=len(p)
        tot+=k
        if tot>lim: return None
        for combo in itertools.product(*per):
            z=[g for f in combo for g in f];C=0
            for g in z:C|=g
            key=tuple(sorted([v for i,v in enumerate(val) if not C>>i&1]+[S[g] for g in z]))
            if seen.setdefault(key,C)!=C: return False
    return True
