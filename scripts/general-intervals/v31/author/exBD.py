"""moves.md, 37.2 and 37.3: search for values for given shapes with fast filters before Diag.   exBD.py seed seconds"""
import sys,time,random,pickle
from itertools import permutations,combinations
import numpy as np, sympy as sp
from scipy.optimize import linprog
from crit import *
def fastreals(W,y,stop):
    n=len(W);s=np.zeros(1<<n,dtype=np.int64)
    for i in range(n): s[1<<i:2<<i]=s[:1<<i]+W[i]
    L={t:[int(m) for m in np.nonzero(s==t)[0]] for t in set(y)};out=set();ys=sorted(y,key=lambda t:len(L[t]))
    def go(i,used,acc):
        if len(out)>stop: return
        if i==len(ys): out.add(T(acc));return
        for m in L[ys[i]]:
            if not m&used: go(i+1,used|m,acc+[T(W[j] for j in range(n) if m>>j&1)])
    go(0,0,[]);return out
def search(R1,R0,LIM,tag,box,want=1):
    let=sorted(set(''.join(R1)));vec=lambda c:[c.count(l) for l in let];t0=time.time();st=Counter();bases=[];out=[]
    ps=list(permutations(range(len(R0))));random.shuffle(ps);ps.sort(key=lambda p:0)
    for p in ps[:720]:
        M=np.array([[a-b for a,b in zip(vec(R1[i]),vec(R0[p[i]]))] for i in range(len(R1))]);N=sp.Matrix(M).nullspace()
        if not N: continue
        Z=[]
        for n in N:
            l=sp.ilcm(*[sp.Rational(e).q for e in n]);Z.append([int(e*l) for e in n])
        Z=np.array(Z)
        if any(not Z[:,i].any() for i in range(len(let))) or any((Z[:,i]==Z[:,j]).all() for i in range(len(let)) for j in range(i)): continue
        # sums of subgroups that are always equal to a letter
        G=[T(c) for R in (R1,R0) for C in R for k in range(2,len(C)+1) for c in combinations(C,k)]
        GV=np.array([vec(c) for c in set(G)]);P=GV@Z.T
        if any((P==Z[:,i]).all(axis=1).any() for i in range(len(let))): st['identically not sum-free']+=1;continue
        r=linprog([0]*len(Z)+[-1],A_ub=np.hstack([-Z.T,np.ones((len(let),1))]),b_ub=np.zeros(len(let)),bounds=[(-1,1)]*len(Z)+[(None,1)])
        if r.status or -r.fun<1e-6: st['no positive solution']+=1;continue
        bases.append((p,Z,GV,r.x[:-1]))
    print(tag,'usable matchings',len(bases),dict(st),flush=True)
    while bases and time.time()-t0<LIM and len(out)<want:
        p,Z,GV,c0=random.choice(bases);c=np.rint(box*(c0+np.random.normal(0,1,(4000,len(Z)))*random.choice((.05,.2,.6)))).astype(np.int64);x=c@Z;x=x[(x>0).all(axis=1)]
        for r in x[:60]:
            if len(set(r))<len(r): continue
            st['positive']+=1
            if np.isin(GV@r,r).any(): continue
            st['sum-free']+=1;val={l:int(k) for l,k in zip(let,r)};W=T(val[l] for C in R1 for l in C);y=T(sum(val[l] for l in C) for C in R1)
            if len(fastreals(W,y,2))!=2: continue
            st['two realizations']+=1
            P=Diag(W,y);nt=sum(len(F)>1 for F in P.fib.values());st['nontrivial fibres',nt]+=1
            if nt==1: out.append((val,P));break
        if time.time()-t0>LIM: break
    print(tag,dict(st),round(time.time()-t0,1),flush=True);return out
if __name__=='__main__':
    seed=int(sys.argv[1]);random.seed(seed);np.random.seed(seed);L=float(sys.argv[2])
    a=search(['uuuv','xab','xce','yfd','zh'],['uvz','uae','ubf','cdh','xxy'],L*.4,'A',400)
    b=search(['pp','ppq','Xab','Xec','Xfh','Yz'],['pqz','pae','pbf','pch','XX','XY'],L*.6,'B',400)
    for n,s in (('A',a),('B',b)):
        for v,P in s: print(n,v,P.W,P.y,len(P.D),P.R)
    pickle.dump([[(v,P.W,P.y) for v,P in s] for s in (a,b)],open('exBD.pkl','wb'))
