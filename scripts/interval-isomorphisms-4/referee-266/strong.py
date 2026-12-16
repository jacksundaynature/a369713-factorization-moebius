"""strong form of the main theorem on mass<=M normal forms: every iso Phi: down(x)->down(y)
(x,y normal, same class, both in the mass<=M list) equals Psi o alpha, Psi monomial-induced,
alpha a product of automorphisms of the small components (9 types) of x."""
import sys, time, pickle
from itertools import product as iprod
from lib266 import *
from p44mono import mono
M=int(sys.argv[1]); LIM=int(sys.argv[2]); ISOLIM=int(sys.argv[3])
X,classes,NF=pickle.load(open('mass%d.pkl'%M,'rb'))
DD=2*M
SMALL=set()
for spec in [['u5'],['u3','u2'],['u3','u3'],['u4','u2'],['u2v','u2'],['u2v','uv'],['u2v','uv2'],['u2v','u2c'],['u2v','u2v']]:
    SMALL.add(canon([mono(s) for s in spec]))
def components(x):
    x=list(x); n=len(x); comp=list(range(n))
    def f(i):
        while comp[i]!=i: i=comp[i]
        return i
    for i in range(n):
        for j in range(i+1,n):
            if shares(x[i],x[j]): comp[f(i)]=f(j)
    g={}
    for i in range(n): g.setdefault(f(i),[]).append(x[i])
    return list(g.values())
def alphas(x,P):
    comps=components(x)
    fac=[]
    for K in comps:
        if canon(K) in SMALL:
            PK=Poset(K); fac.append((K,PK,isos(PK,PK)))
    res=[]
    for choice in iprod(*[a for _,_,a in fac]):
        perm=[0]*P.n
        for i,z in enumerate(P.el):
            parts=[]; rest=list(z)
            for (K,PK,_),b in zip(fac,choice):
                zk=tuple(sorted(m for m in z if any(le(m,B) for B in K)))
                for m in zk: rest.remove(m)
                parts+=list(PK.el[b[PK.idx[zk]]])
            perm[i]=P.idx[tuple(sorted(parts+rest))]
        res.append(perm)
    return res, len(fac)
def induced(P,Q,f):
    psi={}
    for i in range(P.n):
        if P.simple(i):
            if not Q.simple(f[i]): return False
            psi[P.el[i][0]]=Q.el[f[i]][0]
        elif Q.simple(f[i]): return False
    for i in range(P.n):
        if tuple(sorted(psi[m] for m in P.el[i]))!=Q.el[f[i]]: return False
    return True
t0=time.time()
normal=[x for x in X if NF[x]==pad(x,DD)]
stats=dict(x=0,skipped=0,isos=0,bad=0,fixed=0,fail=0,withsmall=0,toomany=0)
for c in classes:
    ns=[x for x in c if x in set(normal)]
    for x in ns:
        P=Poset(pad(x,DD))
        if P.n>LIM: stats['skipped']+=1; continue
        stats['x']+=1
        A,nsmall=alphas(pad(x,DD),P)
        if nsmall: stats['withsmall']+=1
        for y in ns:
            Q=Poset(pad(y,DD))
            try: fs=isos(P,Q,limit=ISOLIM)
            except RuntimeError: stats['toomany']+=1; continue
            for f in fs:
                stats['isos']+=1
                if not induced(P,Q,f):
                    stats['bad']+=1
                    if any(induced(P,Q,[f[a[i]] for i in range(P.n)]) for a in A): stats['fixed']+=1
                    else:
                        stats['fail']+=1; print('FAIL', showe(x), '->', showe(y), flush=True)
print(stats, '%.1fs'%(time.time()-t0))
