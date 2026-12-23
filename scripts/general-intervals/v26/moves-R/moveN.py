"""Move (N*) with the extra shape T4a: uuuu -> {uu,uuu} (rule R2, k=4, eps=0).  Move (N): checker written from Definition N (moves25.md).  X, X' sets of groups aab; psi: M-X -> M'-X'."""
from collections import Counter
from lib import *
def shape(g):
    c=Counter(g); s=sorted(c.values())
    return {(1,2):'T2',(3,):'T3a',(1,3):'T3b',(4,):'T4a'}.get(tuple(s)) if len(g) in (3,4) else None
def is_aab(g): return shape(g)=='T2'
def uval(g):
    c=Counter(g); return max(c,key=lambda v:c[v])
def eps(g):
    sh=shape(g);u=uval(g)
    if sh=='T2':
        b=[v for v in g if v!=u][0]; return [(u,u),T((u,b))]
    if sh=='T3a': return [(u,u),(u,u)]
    if sh=='T4a': return [(u,u),(u,u,u)]
    v=[x for x in g if x!=u][0]; return [(u,u),T((u,u,v))]
def eX(f,X): return T(sum([eps(g) if g in X else [g] for g in f],[]))
def cX(k,X):
    """pair decoding (Lemma 6.3): replace eps(g) by g whenever eps(g) is a sub-multiset of k"""
    k=Counter(k)
    for g in sorted(X,key=len,reverse=True):
        e=Counter(eps(g))
        while not e-k: k-=e;k[g]+=1
    return T(k.elements())
def hyp(P,X):
    """(N1),(N2); returns list of failures"""
    bad=[];cW=Counter(P.W)
    for g in X:
        sh=shape(g)
        if sh is None: bad.append(('shape',g));continue
        a=uval(g)
        if cW[a]!=(2 if sh=='T2' else 3): bad.append(('N1',g))
        if sh=='T3b' and (a,a,a) not in X: bad.append(('closure',g))
        for R in P.R:
            for C in R:
                if contains(C,g) and C!=g and not (sh=='T3a' and C in X and shape(C)=='T3b'): bad.append(('N2',g,C))
    return bad
def hypstar(P,X):
    """(N2),(N3) and, instead of (N1): (A) in a realization with class g every other class has the apex at most once and, for T2, shares at most one element with g; (B) eps(g) not in D"""
    bad=[x for x in hyp(P,X) if x[0]!='N1']
    for g in X:
        if shape(g) is None: continue
        if T(eps(g)) in P.D: bad.append(('B',g))
        for R in P.R:
            if g in R:
                L=list(R);L.remove(g)
                u=max(g,key=g.count)
                if any(C.count(u)>=2 or (len(g)==3 and sum((Counter(C)&Counter(g)).values())>=2) for C in L): bad.append(('A',g))
    return bad
def canon(A,B,a):
    ia={v:u for u,v in a.items()}
    X=frozenset(g for g in A.M if len(a[(g,)])!=1);X1=frozenset(g for g in B.M if len(ia[(g,)])!=1)
    return X,X1,{g:a[(g,)][0] for g in A.M-X}
KEYS=('psi_bij','a','b','alpha_into_D','alpha_bij','c','order','real')
def isform(A,B,a,X,X1,psi):
    r=check(A,B,X,X1,psi)
    return all(r.get(z) for z in KEYS) and all(r['alpha'][f]==a[f] for f in A.D)
def check(A,B,X,X1,psi):
    """returns dict of results of (a),(b),(c) and of the theorem's conclusions"""
    out={}
    out['hypA']=hyp(A,X);out['hypB']=hyp(B,X1)
    MA=A.M-set(X);MB=B.M-set(X1)
    out['psi_bij']=set(psi)==MA and set(psi.values())==MB and len(set(psi.values()))==len(MA)
    if not out['psi_bij']: return out
    ok=True
    for t in MA:
        S1={T(psi[h] for h in k) for k in packs(t) if all(h in MA for h in k)}
        S2={k for k in packs(psi[t]) if all(h in MB for h in k)}
        if S1!=S2: ok=False
    out['a']=ok
    if any(h in X for f in A.D for h in eX(f,X)): out['b']=False;return out   # an expansion contains a member of X: psi undefined there
    imgs=[eX(T(psi[h] for h in eX(R,X)),()) for R in A.R]
    eB={eX(R,X1):R for R in B.R}
    out['b']=sorted(imgs)==sorted(eB) and len(set(imgs))==len(imgs)
    if not out['b']: return out
    al={}
    for f in A.D:
        k=T(psi[h] for h in eX(f,X)); al[f]=cX(k,X1)
    out['alpha_into_D']=all(al[f] in B.D and eX(al[f],X1)==T(psi[h] for h in eX(f,X)) for f in A.D)
    out['alpha_bij']=len(set(al.values()))==len(B.D)
    if not (out['alpha_into_D'] and out['alpha_bij']): return out
    # (c): non-realizations
    RA=set(A.R);RB=set(B.R);c=True
    for v,fs in A.fib.items():
        fs=[f for f in fs if f not in RA]
        if len(fs)<2: continue
        if len({B.val[al[f]] for f in fs})!=1: c=False
    inv={w:f for f,w in al.items()}
    for v,fs in B.fib.items():
        fs=[f for f in fs if f not in RB]
        if len(fs)>=2 and len({A.val[inv[f]] for f in fs})!=1: c=False
    out['c']=c
    out['order']=all({al[h] for h in lcov(f) if h in A.D}=={h for h in lcov(al[f]) if h in B.D} for f in A.D)
    out['real']=all(al[R] in RB for R in RA)
    out['alpha']=al
    return out
