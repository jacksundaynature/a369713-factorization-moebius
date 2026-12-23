"""moves.md, Proposition 34.3: k in e_X(R), e_X(S): same source in A iff psi(k) has same source in R',S'. Moves (N*) (no units), X != {} != X1.
usage: testL.py C (census) | testL.py L seed (automorphisms of random small pairs)"""
import pickle,time,random,sys
from combo import *
st=Counter();t0=time.time()
def srcs(R,X):
    d={}
    for c in R:
        for m in (eps(c) if c in X else [c]): d.setdefault(m,set()).add(c)
    return d
def test(C,D,b,tag):
    X,X1,psi=canon(C,D,b)
    if not X or not X1 or not all(shape(x) for x in X|X1) or hypstar(C,X)+hypstar(D,X1): return
    if not isform(C,D,b,X,X1,psi): st[tag,'not (N*)']+=1;return
    st[tag,'moves',tuple(sorted({shape(x) for x in X|X1}))]+=1
    im={R:srcs(b[R],X1) for R in C.R}; so={R:srcs(R,X) for R in C.R}
    for R in C.R:
        if any(len(v)!=1 for v in so[R].values()): st[tag,'VIOLATION unique source in R']+=1
    for i,R in enumerate(C.R):
        for S in C.R[:i]:
            for k in set(so[R])&set(so[S]):
                e=so[R][k]==so[S][k]; f=im[R].get(psi[k])==im[S].get(psi[k])
                if psi[k] not in im[R] or psi[k] not in im[S]: st[tag,'VIOLATION member']+=1
                st[tag,'same source A',e,'same source B',f]+=1
if sys.argv[1]=='C':
    for g,P,res in reversed(pickle.load(open('../../v27/census/stage2.pkl','rb'))):
        if time.time()-t0>55: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P[k[0]]),Diag(*P[k[1]]);st['pairs']+=1
            for a in isos(A,B,6): test(A,B,a,'C')
else:
    random.seed(int(sys.argv[2]))
    while time.time()-t0<55:
        vals=random.sample(range(2,26),random.randint(3,5));W=T(random.choice(vals) for _ in range(random.randint(5,8)))
        L=list(W);random.shuffle(L);cl=[];i=0
        while i<len(L):
            n=random.choice((2,3,3,4));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2 or len(cl)<2: continue
        try: P=Diag(W,T(sum(c) for c in cl))
        except Exception: st['not faithful']+=1;continue
        if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in W for g in P.M) or len(P.D)>400 or len(P.R)<2: continue
        st['pairs']+=1
        for a in isos(P,P,12): test(P,P,a,'L')
for k,v in sorted(st.items(),key=str): print(k,v)
