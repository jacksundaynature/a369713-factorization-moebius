"""moves.md, Section 34: moves (N*) with X != {} != X1 (no units).  Table: unique sources? (*) on A? (*) on B?  versus: is alpha a single (B')?
usage: testM.py C seed (census, random order) | testM.py L seed (automorphisms and isos of random small pairs)"""
import pickle,time,random,sys
from combo import *
st=Counter();t0=time.time();ex={}
def star(P,X): return not any(overlap(g,c) for g in X for R in P.R for c in R if c!=g)
def uniq(P,X):
    d={}
    for R in P.R:
        for c in R:
            for m in (eps(c) if c in X else [c]): d.setdefault(m,set()).add(c)
    return all(len(v)==1 for v in d.values())
def cancel(S):
    """removing the common members of two equivalent non-realizations of the rewritten system keeps them equivalent; None or a witness"""
    for fs in S.fib:
        for i,k in enumerate(fs):
            for l in fs[:i]:
                ck,cl=Counter(k),Counter(l);k1,l1=T((ck-cl).elements()),T((cl-ck).elements())
                if len(k1)==len(k): continue
                if k1 not in S.D or l1 not in S.D: return ('not in D',k,l)
                if S.val[k1]!=S.val[l1]: return (k,l)
    return None
def test(C,D,b):
    X,X1,psi=canon(C,D,b)
    if not X or not X1 or not all(shape(x) for x in X|X1) or hypstar(C,X)+hypstar(D,X1): return
    if len(C.D)>1500: st['skipped big']+=1;return
    ok,info=bprime(Sys(C,frozenset()),Sys(D,frozenset()),b)
    if not isform(C,D,b,X,X1,psi): st['not N*']+=1;return
    wA,wB=cancel(Sys(C,X)),cancel(Sys(D,X1))
    epsX={m for x in X for m in eps(x)};epsX1={m for x in X1 for m in eps(x)}
    Q=not any(psi[m] in epsX1 for m in epsX) and not any(m in epsX for m in psi if psi[m] in epsX1 and m in epsX)
    Qb=not any(psi.get(m) in epsX1 for m in epsX)
    inv={v:k for k,v in psi.items()};Qc=not any(inv.get(m) in epsX for m in epsX1)
    key=('Q',Qb and Qc,'cancellative',wA is None,wB is None,'unique src',uniq(C,X),uniq(D,X1),'(*)',star(C,X),star(D,X1),"B'",ok,'shapes',tuple(sorted({shape(x) for x in X|X1})),'reals>1',len(C.R)>1)
    st[key]+=1
    if not ok: st['reason',info[0] if isinstance(info,tuple) else info]+=1
    if key not in ex or len(C.D)<ex[key][0]: ex[key]=(len(C.D),C.W,C.y,D.W,D.y,sorted(X),sorted(X1),C.R[:3],info,'witness',wA)
random.seed(int(sys.argv[2]))
if sys.argv[1]=='C':
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
    for g,P,res in S7:
        if time.time()-t0>55: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
            for a in isos(A,B,3): test(A,B,a)
else:
    while time.time()-t0<55:
        vals=random.sample(range(2,26),random.randint(3,5));W=T(random.choice(vals) for _ in range(random.randint(5,8)))
        L=list(W);random.shuffle(L);cl=[];i=0
        while i<len(L):
            n=random.choice((2,3,3,4));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2 or len(cl)<2: continue
        try: P=Diag(W,T(sum(c) for c in cl))
        except Exception: continue
        if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in W for g in P.M) or len(P.D)>250: continue
        st['pairs']+=1
        for a in isos(P,P,8): test(P,P,a)
for k,v in sorted(st.items(),key=str): print(v,k)
print()
for k,v in sorted(ex.items(),key=str): print(k,'\n   ',v)
