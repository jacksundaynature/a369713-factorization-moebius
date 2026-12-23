"""moves.md, 36.14, second example: Example 35.14 (values u=116, v=10007, w=2v-u) plus the base of general-intervals 9.8.
A=(W,y) has (C1),(C2) at g=uuuv, (C3) fails; A -> B is one-sided (R) with X={uuu,g} and not a single (B')."""
import sys,time
sys.argv=['x','1','0']
from crit import *
from repl2 import separated
from testAM import kind
t0=time.time()
def build(u,v,r):
    w=2*v-u
    base=[[38,43,70,155],[38,77,119],[40,114],[76,118]]
    return w,[[r(x) for x in c] for c in base]
def pres(u,v,r,B=False):
    w,base=build(u,v,r);g=[u,u,u,v]
    q=[g if not B else [u,u],[u,v,w],[u,w],[v,v],[v,v,v]]+([[u,u,v]] if B else [])
    cl=q+base;return T(sum(cl,[])),T(sum(c) for c in cl)
def info(n,D): print(n,'families',len(D.D),'realizations',len(D.R),round(time.time()-t0,1),flush=True)
new={38:380003,43:430007,70:700027,155:1550081,77:770039,119:1190029,40:400031,114:1140053,76:760043,118:1180049}
bad=lambda x:x
u,v=116,10007;g=T((u,u,u,v))
A=Diag(*pres(u,v,bad));info('A',A);print('all classes >=2',all(len(c)>1 for R in A.R for c in R),'kind',kind(A,g,u,v),'separated',bool(separated(A,g,u,v,3)),round(time.time()-t0,1),flush=True)
Q=Diag(*pres(u,v,bad,True));info('C1 pair (W+u,y-..)',Q);print('realizations without uu',sum((u,u) not in R for R in Q.R),flush=True)
B=Diag(*pres(u,v,new.get,True));info('B generic',B)
A1=Diag(*pres(u,v,new.get));info('A1 generic',A1);print('g separated in A1',bool(separated(A1,g,u,v,3)),round(time.time()-t0,1),flush=True)
def rn(m): return T(new.get(x,x) for x in m)
def glue(f): return T(rn(m) for m in f)
def ex(f):
    o=[]
    for m in f:
        o+= [(u,u),(u,u)] if m==(u,u,u) else [(u,u),(u,u,v)] if m==g else [m]
    return T(o)
def iso(X,Y,h):
    return set(h.values())==set(Y.D) and len(X.D)==len(Y.D) and all({h[x] for x in lcov(f)}==set(lcov(h[f])) for f in X.D) and {frozenset(h[f] for f in F) for F in X.fib.values()}=={frozenset(F) for F in Y.fib.values()}
print('A->A1 gluing',iso(A,A1,{f:glue(f) for f in A.D}),'A->B iso',iso(A,B,{f:ex(glue(f)) for f in A.D}),round(time.time()-t0,1),flush=True)
