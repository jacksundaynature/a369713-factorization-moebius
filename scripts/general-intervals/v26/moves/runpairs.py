"""usage: runpairs.py {18|20|13} part parts.  For each pair: faithful?, intervals sizes, group-preserving isomorphisms (= local gluings) , all diagram isomorphisms, (N), (N*), expansion form."""
import sys,pickle,time
from collections import Counter
from lib import *; from moveN import *; from strict import *
def colored(P):
    P2=Diag(P.W,P.y);P2.c0=[x+(1000 if j<len(P2.N) and len(P2.N[j])==1 else 0) for j,x in enumerate(P2.c0)];return P2
def load(kind):
    if kind=='18':
        for i,(k,n,cl,_) in enumerate(pickle.load(open('L18.pkl','rb'))): yield i,cl[0][0],cl[1][0]
    elif kind=='20':
        f=lambda s:tuple(T(map(int,p.split())) for p in s.split(';'))
        for l in open('r7pairs.txt'):
            if not l.strip(): continue
            i,rest=l.strip().split(' ',1);a,b=rest.split('|');yield int(i),f(a),f(b)
    else:
        for a in pickle.load(open('L13.pkl','rb')): yield a
if __name__=='__main__':
    kind,p,q=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);LIM=200000;out=[]
    for n,(i,x,z) in enumerate(load(kind)):
        if n%q!=p: continue
        t0=time.time();A=Diag(*x);B=Diag(*z);glu=len(isos(colored(A),colored(B),1));I=isos(A,B,LIM);st=Counter();sz=Counter();best=None
        for a in I:
            X,X1,psi=canon(A,B,a);s=not(hyp(A,X)+hyp(B,X1));r=not(hypstar(A,X)+hypstar(B,X1));f=isform(A,B,a,X,X1,psi)
            st[('N' if s else '-')+('N*' if r else '-')+(' form' if f else ' noform')]+=1
            if r: sz[len(X),len(X1)]+=1
            key=(not r,not s,len(X)+len(X1),sorted(X),sorted(X1))
            if best is None or key<best[0]: best=(key,X,X1,psi,a)
        com=[len(set.intersection(*[set(R) for R in P.R])) for P in (A,B)]
        fm=lambda S:', '.join('·'.join(map(str,g)) for g in sorted(S)) or '-'
        print(i,'rank',len(A.W)-len(A.y),'I',len(A.fib),len(B.fib),'D',len(A.D),len(B.D),'R',len(A.R),'common',com,'gluing',glu,'isos',len(I),dict(st),'sizes',dict(sz),'| X',fm(best[1]) if best else None,'| X1',fm(best[2]) if best else None,round(time.time()-t0),flush=True)
        out.append((i,x,z,len(I),dict(st),dict(sz),best and best[1:4]))
    pickle.dump(out,open('out_%s_%d.pkl'%(kind,p),'wb'))
