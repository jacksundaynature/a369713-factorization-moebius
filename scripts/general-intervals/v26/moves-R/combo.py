"""Combined move (R): open rewriting e_X (shapes T2,T3a,T3b,T4a; conditions (A),(B),(N2),(N3)) followed by a (B') of the
expanded systems {e_X(R)}, followed by decoding c_X'.  For an isomorphism a of diagrams this module tests
 single (N*) [with T4a], single (B'), and the combined move."""
from collections import Counter
from itertools import combinations
from lib import *; from moveN import *
class Sys:
    def __init__(s,P,X):
        s.P=P;s.X=X;s.e={f:eX(f,X) for f in P.D};s.inv={v:k for k,v in s.e.items()}
        s.Rs=[s.e[R] for R in P.R];s.D=set(s.e.values());s.val={s.e[f]:P.val[f] for f in P.D}
        s.M={g for f in s.D for g in f};s.real=set(s.Rs)
        fib={}
        for f,v in s.val.items(): fib.setdefault(v,[]).append(f)
        s.fib=[[f for f in fs if f not in s.real] for fs in fib.values()]
        s.fib=[fs for fs in s.fib if len(fs)>1]
def restr(f,U): return T(g for g in f if any(contains(E,g) for E in U))
def isunit(S,U):
    cU=Counter(U);hit=False
    for R in S.Rs:
        c=Counter(R)
        if not cU-c:
            hit=True
            if any(overlap(C,E) for C in (c-cU).elements() for E in U): return False
        elif any(overlap(C,E) for C in R for E in U): return False
    if not hit: return False
    full=((),T(U))
    for fs in S.fib:
        rs={restr(f,U) for f in fs}
        if len(rs)>1 and not rs<=set(full): return False
    return True
def allunits(S):
    c={T(x) for R in S.Rs for k in range(1,len(R)+1) for x in combinations(R,k)}
    return sorted([U for U in c if isunit(S,U)],key=len)
def bprime(S,S1,b):
    """is the order isomorphism b: S.D -> S1.D (dict) a (B') of the two systems?  Units: minimal ones forced by the bad groups."""
    ib={v:k for k,v in b.items()}
    bad=[g for g in S.M if len(b[(g,)])!=1];bad1=[h for h in S1.M if len(ib[(h,)])!=1]
    if not bad and not bad1: return True,[]
    us=allunits(S);need=[(g,) for g in bad]+[ib[(h,)] for h in bad1];sysU=[]
    for k in need:
        if any(all(any(contains(E,g) for E in U) for g in k) for U in sysU): continue
        c=[U for U in us if all(any(contains(E,g) for E in U) for g in k)]
        if not c: return False,('no unit for',k)
        sysU.append(c[0])
    # merge units with overlapping classes
    ch=True
    while ch:
        ch=False
        for i in range(len(sysU)):
            for j in range(i):
                if any(overlap(C,E) or C==E for C in sysU[i] for E in sysU[j]):
                    m=[U for U in us if not Counter(sysU[i])-Counter(U) and not Counter(sysU[j])-Counter(U)]
                    if not m: return False,'merge'
                    sysU[j]=m[0];del sysU[i];ch=True;break
            if ch: break
    for U in sysU:
        if U not in S.D or b[U] not in S1.D or not isunit(S1,b[U]): return False,('image not unit',U)
    U1=[b[U] for U in sysU]
    inU=lambda g,L:any(contains(E,g) for U in L for E in U)
    for f in S.D:
        ker=[g for g in f if not inU(g,sysU)];parts=[restr(f,U) for U in sysU]
        if T(sum(parts,())+tuple(ker))!=f: return False,'parts'
        img=[]
        for g in ker:
            h=b[(g,)]
            if len(h)!=1 or inU(h[0],U1): return False,'kernel'
            img.append(h[0])
        if T(sum((b[p] for p in parts),())+tuple(img))!=b[f]: return False,'formula'
    return True,sysU
def maxopen(P,X):
    X=set(g for g in X if shape(g))
    while True:
        bb={x[1] for x in hypstar(P,X)}
        if not bb: return frozenset(X)
        X-=bb
def classify(A,B,a):
    X0,X1,psi=canon(A,B,a);r={}
    r['N*']=all(shape(g) for g in X0|X1) and not(hypstar(A,X0)+hypstar(B,X1)) and isform(A,B,a,X0,X1,psi)
    SA,SB=Sys(A,frozenset()),Sys(B,frozenset())
    r["B'"]=bprime(SA,SB,a)[0]
    if r['N*'] or r["B'"]: r['R']=True;return r
    X=maxopen(A,X0);Y=maxopen(B,X1);SA,SB=Sys(A,X),Sys(B,Y)
    b={SA.e[f]:SB.e[a[f]] for f in A.D}
    ok,info=bprime(SA,SB,b);r['R']=ok;r['info']=(sorted(X),sorted(Y),info)
    return r
