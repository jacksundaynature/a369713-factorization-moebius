"""moves.md, 36.15, item 3.  Random A with a class g=uuuv common to all realizations, X={uuu,g}, B=(W+u, y-sigma(g)+2u+(sigma(g)-u)).
When e_X is an isomorphism of diagrams (a one-sided move (N*) without units): (1) every class containing uu is g; (2) a group m not of type G with the sum of a type-G group t
occurs only for t=g and m a class; how often is g separated; single (B')?     testAD.py seed seconds"""
import sys,time,random
from crit import *
from repl2 import separated,typeG
random.seed(int(sys.argv[1]));LIM=float(sys.argv[2]);t0=time.time();st=Counter();seen=set();e=frozenset();ex={}
def expand(A,u,v):
    g=T((u,u,u,v));X=frozenset({(u,u,u),g});s=sum(g)
    if not all(g in R for R in A.R): return 'not common',None,None,None
    if hypstar(A,X): return 'not admissible*',None,None,None
    y=list(A.y);y.remove(s)
    try: B=Diag(T(A.W+(u,)),T(y+[2*u,s-u]))
    except Exception: return 'B not faithful',None,None,None
    a={f:eX(f,X) for f in A.D}
    if set(a.values())!=set(B.D) or len(set(a.values()))!=len(A.D): return 'not a bijection',None,None,None
    for f in A.D:
        if {a[x] for x in lcov(f)}!=set(lcov(a[f])): return 'order',None,None,None
    if {frozenset(a[f] for f in F) for F in A.fib.values()}!={frozenset(F) for F in B.fib.values()}: return 'equivalence',None,None,None
    return 'move',B,a,g
def look(A,u,v,tag):
    r,B,a,g=expand(A,u,v);st[tag,r]+=1
    if r!='move': return
    if any(Counter(C)[u]>1 and C!=g for R in A.R for C in R): st[tag,'VIOLATION 1']+=1;print('V1',A.W,A.y)
    cls={C for R in A.R for C in R};bad=[(t,m) for t in A.M if typeG(t,u,v,g) for m in A.M if not typeG(m,u,v,g) and sum(t)==sum(m)]
    if any(t!=g or m not in cls for t,m in bad): st[tag,'VIOLATION 2']+=1;print('V2',A.W,A.y,bad)
    sep=bool(separated(A,g,u,v,3));bp=crit(Sys(A,e),Sys(B,e),a)[0];k=(tag,'separated',sep,'(C2) fails',bool(bad),"single (B')",bp,'realizations>1',len(A.R)>1);st[k]+=1
    if k not in ex or len(A.D)<ex[k][0]: ex[k]=(len(A.D),A.W,A.y,A.R)
A=Diag(T([1600]*4+[2700]*6+[3800,3701,3799]),(5400,5400,7500,7500,8100));look(A,1600,2700,'fixed')
while time.time()-t0<LIM:
    vals=random.sample(range(1,24),random.randint(3,7));u,v=vals[:2];L=[random.choice(vals) for _ in range(random.randint(2,8))]
    if random.random()<.5: L=[u,v]+L
    cl=[[u,u,u,v]];i=0
    while i<len(L): n=random.choice((2,2,3));cl.append(L[i:i+n]);i+=n
    if len(cl[-1])<2: continue
    W,y=T(sum(cl,[])),T(sum(c) for c in cl)
    if (W,y,u,v) in seen: continue
    seen.add((W,y,u,v))
    try: P=Diag(W,y)
    except Exception: continue
    if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>400: continue
    look(P,u,v,'random')
for k,n in sorted(st.items(),key=str): print(n,k,ex.get(k,''))
