"""Random REDUCED SUM-FREE pairs only (lib.Diag refuses others).
lemma mode: maximal X with (N2),(N3) and (N1) / (N1*) : e_X injective, c_X e_X = id, branch order isomorphisms.  controls: ctlN1 (only (N2),(N3)), ctlN2 (drop (N2), keep (A),(B),(N3)).
iso mode: all automorphisms / isomorphisms of diagrams, classified by (N1),(N*),(N2) and expansion form."""
import sys,random,time
from collections import Counter,defaultdict
from lib import *; from moveN import *
mode,seed,sec=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);rng=random.Random(seed);t0=time.time();st=Counter()
def packs_into(k,l):
    k=sorted(k,key=len,reverse=True);rem=[Counter(t) for t in l]
    def go(i):
        if i==len(k): return True
        c=Counter(k[i])
        for r in rem:
            if not c-r:
                r.subtract(c)
                if go(i+1): return True
                r.update(c)
        return False
    return go(0)
def gen(maxn,maxD,minR):
    while time.time()-t0<sec:
        n=rng.randint(4,maxn);W=[];hi=rng.choice([12,20,40])
        cl=[]
        vals=rng.sample(range(1,hi),rng.randint(2,min(7,hi-1)))
        while len(W)<n:
            s=rng.choice([2,2,3,3,4]);u=rng.choice(vals)
            g=[u]*rng.choice([1,2,2,3]);g=(g+[rng.choice(vals) for _ in range(4)])[:s];cl.append(g);W+=g
        if len(W)>maxn: continue
        try: P=Diag(W,[sum(g) for g in cl])
        except NotFaithful: continue
        if len(P.D)<=maxD and len(P.R)>=minR: yield P
def maximal(P,h,drop=()):
    X={g for g in P.M if shape(g)}
    while True:
        bad={b[1] for b in h(P,X) if b[0] not in drop}
        if not bad: return X
        X-=bad
def lemma(P,X):
    E={f:eX(f,X) for f in P.D};ok=len(set(E.values()))==len(E) and all(cX(E[f],X)==f for f in P.D)
    if not ok: return 'inj/decode FAIL'
    for R in P.R:
        B=list(down(R))
        if {E[f] for f in B}!=down(eX(R,X)): return 'branch FAIL'
        if any(packs_into(f,g)!=packs_into(E[f],E[g]) for f in B for g in B): return 'order FAIL'
    return 'ok'
if mode=='lemma':
    for P in gen(10,250,1):
        for name,h,drop in (('N1',hyp,()),('N*',hypstar,()),('ctlN1',hyp,('N1',)),('ctlN2',hypstar,('N2',))):
            X=maximal(P,h,drop)
            if not X: continue
            v1=bool([b for b in hyp(P,X) if b[0]=='N1']);v2=bool([b for b in hyp(P,X) if b[0]=='N2'])
            if name=='ctlN1' and not [b for b in hypstar(P,X) if b[0] in 'AB']: continue
            if name=='ctlN2' and not v2: continue
            st[name,'viol N1' if v1 else 'N1 ok','T3b' if any(shape(g)=='T3b' for g in X) else '',lemma(P,X)]+=1
else:
    pool=defaultdict(list)
    def test(A,B,kind):
        for a in isos(A,B,500):
            X,X1,psi=canon(A,B,a)
            if not X and not X1: st[kind,'X empty','form' if isform(A,B,a,X,X1,psi) else 'NO FORM']+=1;continue
            if any(shape(g) is None for g in X|X1): st[kind,'other shape']+=1;continue
            h=hyp(A,X)+hyp(B,X1);hs=hypstar(A,X)+hypstar(B,X1)
            st[kind,'N1 '+('fails' if any(b[0]=='N1' for b in h) else 'ok'),'N2 '+('fails' if any(b[0]=='N2' for b in h) else 'ok'),'N3 '+('FAILS' if any(b[0]=='closure' for b in h) else 'ok'),'AB '+('fails' if any(b[0] in 'AB' for b in hs) else 'ok'),'form' if isform(A,B,a,X,X1,psi) else 'no form']+=1
    for P in gen(9,150,1):
        key=(len(P.D),P.n,T(Counter(P.c0).items()),T(sorted(len(v) for v in P.fib.values())))
        for Q in pool[key][:3]:
            if (Q.W,Q.y)!=(P.W,P.y): test(Q,P,'iso')
        if len(pool[key])<3: pool[key].append(P)
        test(P,P,'aut')
for k,v in sorted(st.items(),key=str): print(seed,v,k)
