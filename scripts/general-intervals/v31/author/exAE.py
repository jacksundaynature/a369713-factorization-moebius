"""moves.md, Example 36.13: Example 35.14 (only (N*)) and u^4v -> u^2,u^3v (only (B')) put side by side with independent values."""
from crit import *
from testP import adm
import time
e=frozenset();t0=time.time()
def kinds(A,B,n=50):
    L=isos(A,B,n);S0,S1=Sys(A,e),Sys(B,e);out=Counter();XA,XB=adm(A)[1],adm(B)[1];wit=None
    SA={x:Sys(A,x) for x in XA};SB={y:Sys(B,y) for y in XB}
    for a in L:
        X,Y,_=canon(A,B,a);ns=all(shape(g) for g in X|Y) and not(hypstar(A,X)+hypstar(B,Y));bp=crit(S0,S1,a)[0]
        r=[]
        for x in XA:
            for y in XB:
                c=crit(SA[x],SB[y],{SA[x].e[f]:SB[y].e[a[f]] for f in A.D})
                if c[0]: r.append((sorted(x),sorted(y),c[2]))
        out['N*' if ns else '-',"B'" if bp else '-','R' if r else '-']+=1
        if r and not ns and not bp and wit is None: wit=r[0]
    return len(L),dict(out),wit
P=lambda w,y:Diag(T(w),T(y))
a=[16]*4+[27]*6+[38];ya=[54,54,75,81];b=a+[16];yb=[32,54,54,59,81]
p,q=1000,1700;c=[p]*4+[q];yc=[4*p+q];d=[p]*5+[q];yd=[2*p,3*p+q]
print('part 2 alone',kinds(P(c,yc),P(d,yd)),flush=True)
AA,CC1,CC2,BB=P(a+c,ya+yc),P(b+c,yb+yc),P(a+d,ya+yd),P(b+d,yb+yd)
print([len(x.D) for x in(AA,CC1,CC2,BB)],[len(x.R) for x in(AA,CC1,CC2,BB)],round(time.time()-t0,1),flush=True)
print('A->B',kinds(AA,BB),round(time.time()-t0,1),flush=True)
print('A->C1',kinds(AA,CC1),'C1->B',kinds(CC1,BB),round(time.time()-t0,1))
