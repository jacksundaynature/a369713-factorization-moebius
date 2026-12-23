"""move (R+) of moves.md Section 32: move (R) whose rewritten systems may in addition have a common member G=u^4v (in every rewritten
realization, all other members contain u at most once), mapped by Phi0 = the isomorphism below <G> onto a pair {u'^2,u'^3v'} common to all
target realizations; members uv are mapped like kernel groups.  Test for a given isomorphism (formula on all families; c_full is then automatic)."""
from combo import *
def commons(S):
    out=[]
    com=set.intersection(*[set(R) for R in S.Rs])
    for G in com:
        c=Counter(G)
        if sorted(c.values())==[1,4]:
            u=next(x for x,k in c.items() if k==4);v=next(x for x,k in c.items() if k==1)
            if all(Counter(C)[u]<=1 for R in S.Rs for C in R if C!=G): out.append((G,u,v))
    return out
def bplusG(S,S1,b,G,u,v):
    typeG=lambda g:contains(G,g) and Counter(g)[u]>=2
    h=b[(G,)]
    if len(h)!=2 or not all(x in R for x in h for R in S1.Rs): return False,'target of G'
    ib={y:x for x,y in b.items()}
    bad=[g for g in S.M if not typeG(g) and len(b[(g,)])!=1]
    hset=lambda g:any(contains(x,g) and Counter(g)[max(Counter(x),key=Counter(x).get)]>=2 for x in h)
    bad1=[g for g in S1.M if not hset(g) and len(ib[(g,)])!=1]
    us=allunits(S);sysU=[]
    for k in [(g,) for g in bad]+[ib[(g,)] for g in bad1]:
        if any(all(any(contains(E,g) for E in U) for g in k) for U in sysU): continue
        c=[U for U in us if all(any(contains(E,g) for E in U) for g in k)]
        if not c: return False,('no unit for',k)
        sysU.append(c[0])
    inU=lambda g:any(contains(E,g) for U in sysU for E in U)
    for f in S.D:
        parts=[restr(f,U) for U in sysU];kG=T(g for g in f if typeG(g));ker=[g for g in f if not typeG(g) and not inU(g)]
        img=list(b[kG]) if kG else []
        for p in parts:
            if p: img+=list(b[p])
        for g in ker:
            if len(b[(g,)])!=1: return False,'kernel'
            img.append(b[(g,)][0])
        if T(img)!=b[f]: return False,'formula'
    return True,(G,sysU)
def rplus(A,B,a):
    X0,X1,_=canon(A,B,a);res=[]
    for X,Y in ((maxopen(A,X0),maxopen(B,X1)),(frozenset(),frozenset())):
        for (P,Q,al) in ((A,B,a),(B,A,{v:k for k,v in a.items()})):
            XX,YY=(X,Y) if P is A else (Y,X)
            S,S1=Sys(P,XX),Sys(Q,YY);b={S.e[f]:S1.e[al[f]] for f in P.D}
            for G,u,v in commons(S):
                ok,info=bplusG(S,S1,b,G,u,v)
                if ok: return True,(len(XX),len(YY),info)
                res.append(info)
    return False,res
