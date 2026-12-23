"""moves.md, 36.15, item 4: replacement (ii) and one-sided moves (N*) with shape T3b.  All census comparisons, both directions, at most 4 isomorphisms, every admissible* X with T3b for which
(alpha,X,empty) is (R) without units.  For those not single (B'): is some uuuv in X common to all realizations / separated, and does the replaced pair Q map to B by a gluing or a single (B')?"""
import pickle,time
from crit import *
from testP import adm
from repl2 import separated
S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));st=Counter();t0=time.time();e=frozenset()
def info(A,B,X,tag):
    for g in sorted(x for x in X if shape(x)=='T3b'):
        c=Counter(g);u=next(x for x in c if c[x]==3);v=next(x for x in c if c[x]==1)
        com=all(g in R for R in A.R);Q=separated(A,g,u,v,3) if com else None;r=None
        if Q:
            L=isos(Q,B,50);S1,S2=Sys(Q,e),Sys(B,e);cs=[crit(S1,S2,b) for b in L]
            r='gluing' if any(c[0] and not c[2] for c in cs) else "single (B')" if any(c[0] for c in cs) else 'neither'
        uv=T((u,v));oth=any(contains(C,uv) for R in A.R for C in R if C!=g)
        st[tag,'common',com,'uv elsewhere',oth,'separated',bool(Q),'then',r]+=1
        if tag=='not B': print(A.W,A.y,'X',sorted(X),'->',B.W,B.y,'g',g,'common',com,'separated',bool(Q),r,flush=True)
def run(A,B):
    XA=[X for X in adm(A)[1] if any(shape(g)=='T3b' for g in X)]
    if not XA: return
    S0,SB=Sys(A,e),Sys(B,e)
    for a in isos(A,B,4):
        for X in XA:
            S=Sys(A,X);b={S.e[f]:a[f] for f in A.D}
            if not(all(len(b[(g,)])==1 for g in S.M) and all(len(k)==1 for k,v in b.items() if len(v)==1)): continue
            info(A,B,X,'B' if crit(S0,SB,a)[0] else 'not B')
n=0
for _,P_,res in S7:
    for k,v in res.items():
        if v==('gluing',) or v[0]==0: continue
        A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);n+=1;run(A,B);run(B,A)
    if time.time()-t0>100: print('STOPPED');break
print('comparisons',n,'time',round(time.time()-t0));[print(v,k) for k,v in st.items()]
