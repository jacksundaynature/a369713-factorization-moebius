"""Continuation of exAR.py: sum-freeness, and the kind of the map A -> B.  Own construction of A and B only."""
import sys,time
src=open('exAR.py').read().split("def info")[0];exec(src)
new={38:380003,43:430007,70:700027,155:1550081,77:770039,119:1190029,40:400031,114:1140053,76:760043,118:1180049}
u,v=116,10007;g=T((u,u,u,v));uuu=(u,u,u)
A=Diag(*pres(u,v,lambda x:x));B=Diag(*pres(u,v,new.get,True))
print('sum-free A',not({sum(m) for m in A.M}&set(A.W)),'B',not({sum(m) for m in B.M}&set(B.W)),'realizations of A',[[m for m in R if max(m)>=116 and not set(m)&set(new)] for R in A.R],round(time.time()-t0,1),flush=True)
def ex(f):
    o=[]
    for m in f:
        m=T(new.get(x,x) for x in m);o+=[(u,u),(u,u)] if m==uuu else [(u,u),(u,u,v)] if m==g else [m]
    return T(o)
a={f:ex(f) for f in A.D};e=frozenset();X=frozenset({uuu,g})
print('X admissible*',hypstar(A,X)==[])
SA,SB,SX=Sys(A,e),Sys(B,e),Sys(A,X)
print("single (B')",crit(SA,SB,a)[:2],'(R) X={uuu,g}',crit(SX,SB,{SX.e[f]:a[f] for f in A.D})[:2],round(time.time()-t0,1))
