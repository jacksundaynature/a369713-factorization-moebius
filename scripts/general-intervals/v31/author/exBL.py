"""moves.md, Example 37.3: search for values for given shapes; no classes with two elements except pp, XX; each matching of sums is tested once with large random values (structural extra realizations); exBL.py seed seconds A|B box"""
import sys,random,time,pickle
from collections import Counter
import numpy as np, sympy as sp,warnings
warnings.filterwarnings('ignore')
from itertools import combinations
from scipy.optimize import linprog
import exBD as E
T=E.T
S={'A':(['uuuv','xab','xzc','xeg','xdn','yfrm','his'],['xxxxy','uvz','uae','ubf','cdh','gmi','nrs']),
   'B':(['pp','ppq','Xab','Xzc','Xeg','Xfn','Xmr','Yhis'],['XX','XXXY','pqz','pae','pbf','pch','gmi','nrs'])}
def run(R1,R0,L,box,tag,out):
    let=sorted(set(''.join(R1)));vec=lambda c:[c.count(l) for l in let];t0=time.time();st=Counter();found=[]
    G=np.array([vec(c) for c in {T(c) for R in (R1,R0) for C in R for k in range(2,len(C)+1) for c in combinations(C,k)}])
    V1,V0=np.array([vec(c) for c in R1]),np.array([vec(c) for c in R0])
    while time.time()-t0<L:
        p=random.sample(range(len(R0)),len(R0));D=V1-V0[p]
        if any(set(R1[i])&set(R0[p[i]]) for i in range(len(p))): st['matched classes share a letter']+=1;continue
        # quick impossibilities: difference with one sign only
        if any((d>=0).all() or (d<=0).all() for d in D): st['sign']+=1;continue
        u_,s_,vh=np.linalg.svd(D.astype(float));rk=(s_>1e-9).sum();Z=vh[rk:]
        if any(np.abs(Z[:,i]).max()<1e-9 for i in range(len(let))) or any(np.abs(Z[:,i]-Z[:,j]).max()<1e-9 for i in range(len(let)) for j in range(i)): st['letters equal']+=1;continue
        P=G@Z.T
        if any((np.abs(P-Z[:,i]).max(axis=1)<1e-9).any() for i in range(len(let))): st['identically not sum-free']+=1;continue
        r=linprog([0]*len(Z)+[-1],A_ub=np.hstack([-Z.T,np.ones((len(let),1))]),b_ub=np.zeros(len(let)),bounds=[(-1,1)]*len(Z)+[(None,1)])
        if r.status or -r.fun<1e-6: st['no positive solution']+=1;continue
        N=[]
        for n in sp.Matrix(D).nullspace():
            l=sp.ilcm(*[sp.Rational(e).q for e in n]);N.append([int(e*l) for e in n])
        N=np.array(N);c0=np.linalg.lstsq(N.T.astype(float),Z.T@r.x[:-1],rcond=None)[0];c0/=np.abs(c0).max();st['usable']+=1
        def tryb(b,k,sp_):
            for _ in range(k):
                x=np.rint(b*(c0+np.random.normal(0,sp_,len(N)))).astype(np.int64)@N
                if x.min()<=0 or len(set(x))<len(x) or np.isin(G@x,x).any(): continue
                val={l:int(q) for l,q in zip(let,x)};W=T(val[l] for C in R1 for l in C);y=T(sum(val[l] for l in C) for C in R1)
                if set(W)&set(y): continue
                return val,W,y,E.fastreals(W,y,2)
        q=tryb(40000,40,.05)
        if not q: st['no large value']+=1;continue
        if len(q[3])!=2: st['structural extra']+=1;continue
        st['good matching']+=1;found.append((p,q[:3]))
        for b in (box,2*box,5*box):
            w=None
            for _ in range(6):
                w=tryb(b,60,.15)
                if w and len(w[3])==2: found[-1]=(p,w[:3]);break
            if w and len(w[3])==2: break
        pickle.dump(found,open(out,'wb'))
    print(tag,dict(st),round(time.time()-t0,1));return found
if __name__=='__main__':
    seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);n=sys.argv[3]
    f=run(*S[n],float(sys.argv[2]),int(sys.argv[4]),n,'exBL_%s.pkl'%n)
    for p,(v,W,y) in sorted(f,key=lambda t:sum(t[1][1]))[:3]: print(n,p,v,W,y)
