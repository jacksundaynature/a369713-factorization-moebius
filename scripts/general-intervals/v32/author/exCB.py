"""A pair D for Proposition 38.3 of moves.md (not used in the paper) that is NOT sum-free, with S1 of type II (as B) and S0 of type I (as A) plus a class {X} of one element.
S1={pp,ppq,Xab,Xzc,Xeg,Xfn,Xmr,Yhis}, S0={XXXXY,pqz,pae,pbf,pch,gmi,nrs,X}.  The only allowed coincidence: sigma(K)=X for the class K of S1
whose sum is matched with the class {X}.   exCB.py seed seconds box"""
import sys,random,time,pickle,warnings
from collections import Counter
from itertools import combinations
import numpy as np, sympy as sp
from scipy.optimize import linprog
import exBD as E
warnings.filterwarnings('ignore');T=E.T
R1=['pp','ppq','Xab','Xzc','Xeg','Xfn','Xmr','Yhis'];R0=['XXXXY','pqz','pae','pbf','pch','gmi','nrs','X']
seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);L=float(sys.argv[2]);box=int(sys.argv[3])
let=sorted(set(''.join(R1)));vec=lambda c:[c.count(l) for l in let];t0=time.time();st=Counter();found=[]
Gs=sorted({T(c) for R in (R1,R0) for C in R for k in range(2,len(C)+1) for c in combinations(C,k)});G=np.array([vec(c) for c in Gs])
V1,V0=np.array([vec(c) for c in R1]),np.array([vec(c) for c in R0]);iX=let.index('X')
while time.time()-t0<L:
    p=random.sample(range(8),8)
    if any(set(R1[i])&set(R0[p[i]]) for i in range(8)): st['share']+=1;continue
    K=R1[p.index(7)];kK=Gs.index(T(K))
    D=V1-V0[p];N=[]
    for n in sp.Matrix(D).nullspace():
        l=sp.ilcm(*[sp.Rational(e).q for e in n]);N.append([int(e*l) for e in n])
    if not N: continue
    N=np.array(N);Pm=G@N.T
    # identically equal sums of a group and a letter, other than K = X
    bad=[(g,i) for g in range(len(Gs)) for i in range(len(let)) if (Pm[g]==N[:,i]).all() and not (g==kK and i==iX)]
    if bad or any((N[:,i]==N[:,j]).all() for i in range(len(let)) for j in range(i)): st['identical']+=1;continue
    r=linprog([0]*len(N)+[-1],A_ub=np.hstack([-N.T,np.ones((len(let),1))]),b_ub=np.zeros(len(let)),bounds=[(-50,50)]*len(N)+[(None,1)])
    if r.status or -r.fun<1e-6: st['no positive']+=1;continue
    c0=r.x[:-1];c0/=np.abs(c0).max();st['usable']+=1
    for b in (box,3*box,10*box):
        ok=None
        for _ in range(80):
            x=np.rint(b*(c0+np.random.normal(0,.15,len(N)))).astype(np.int64)@N
            if x.min()<=0 or len(set(x))<len(x): continue
            hit=np.isin(G@x,x);hit[kK]=False
            if hit.any(): continue
            val={l:int(q) for l,q in zip(let,x)};W=T(val[l] for C in R1 for l in C);y=T(sum(val[l] for l in C) for C in R1)
            rr=E.fastreals(W,y,3)
            if len(rr)==2: ok=(p,K,val,W,y);break
            st['realizations %d'%len(rr)]+=1
        if ok: found.append(ok);st['found']+=1;pickle.dump(found,open('exCB.pkl','wb'));break
print(dict(st),round(time.time()-t0,1))
for p,K,v,W,y in sorted(found,key=lambda t:sum(t[3]))[:3]: print(K,v,W,y)
