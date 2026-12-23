"""moves.md, 36.14, first example.  (C1),(C2) hold, (C3) fails, and an isomorphism with a<g> not simple exists.
Base: general-intervals Example 9.8 with G=u^3 replaced by g=u^3 v (v generic), and the classes p^2, p^2 q (p,q generic).
Map: exchange of g with {p^2,p^2 q} below the common classes.   All checks from the definitions."""
import time,sys
sys.argv=["exAP.py","1","0"]          # testAM and testAK read arguments when imported; 0 seconds = no search
from crit import *
from repl2 import separated,typeG
from testAM import kind
t0=time.time()
u=116;v=1009;p,q=20011,300007
base=[[38,43,70,155],[38,77,119],[40,114],[76,118]]
def rest(ex): return sum(ex,[]),[sum(c) for c in ex]
w0,y0=rest(base)
g=T((u,u,u,v))
A0=Diag(T(w0+[u]*3+[v]),T(y0+[3*u+v]));print('A0: families',len(A0.D),'realizations',len(A0.R),'(C1),(C2):',kind(A0,g,u,v),'separated',bool(separated(A0,g,u,v,3)),round(time.time()-t0,1),flush=True)
Q0=Diag(T(w0+[u]*4+[v]),T(y0+[2*u,2*u+v]));print('Q0: families',len(Q0.D),'realizations',Q0.R,round(time.time()-t0,1),flush=True)
P=[(p,p),T((p,p,q))]
A=Diag(T(w0+[u]*3+[v]+[p]*4+[q]),T(y0+[3*u+v,2*p,2*p+q]));print('A: families',len(A.D),'realizations',len(A.R),'reduced sum-free',all(len(c)>1 for R in A.R for c in R),kind(A,g,u,v),round(time.time()-t0,1),flush=True)
# local tables: isomorphism below(g) -> below({p^2,p^2 q}) and back
uu,uv,uuu,uuv=(u,u),(u,v),(u,u,u),(u,u,v);pp,pq,ppq=(p,p),(p,q),(p,p,q)
f1={():(),(uu,):(pp,),(uv,):(pq,),(uuu,):(pp,pp),(uuv,):(ppq,),T((uu,uv)):T((pp,pq)),(g,):T((pp,ppq))}
f2={b:a for a,b in f1.items()}
def al(f):
    a=T(m for m in f if m[0]==u and set(m)<={u,v} and len(m)>1);b=T(m for m in f if set(m)<={p,q});r=[m for m in f if m not in a and m not in b]
    return T(r+list(f1[a])+list(f2[b]))
a={f:al(f) for f in A.D}
print('bijection',set(a.values())==set(A.D),'order',all({a[x] for x in lcov(f)}==set(lcov(a[f])) for f in A.D),flush=True)
print('equivalence',{frozenset(a[f] for f in F) for F in A.fib.values()}=={frozenset(F) for F in A.fib.values()},'a<g>',a[(g,)],round(time.time()-t0,1),flush=True)
