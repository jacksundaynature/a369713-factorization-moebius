"""moves.md, Theorem 35.7: a move (N*) with canonical sets X,X' (T2/T3a) is a single (B') iff (*) holds on both sides and every closure U_kappa has (U2).
Closures are built from the graph of partial matches; the answer is compared with bprime.  testX.py seed [C]"""
import time,random,sys,pickle
from combo import *
st=Counter();t0=time.time();ex=[];small={}
def star(P,X): return all(C==g or not overlap(C,g) for g in X for R in P.R for C in R)
def closures(A,B,X,Y,psi):
    ip={v:k for k,v in psi.items()};V=[(0,g) for g in X]+[(1,g) for g in Y];adj={v:set() for v in V}
    for g in X:
        for h in Y:
            if any(psi[p] in eps(h) for p in eps(g)): adj[0,g].add((1,h));adj[1,h].add((0,g))
    eXs={p for g in X for p in eps(g)};eYs={p for g in Y for p in eps(g)};seen=set();out=[]
    for v in V:
        if v in seen: continue
        K=[];q=[v];seen.add(v)
        while q:
            x=q.pop();K.append(x)
            for y in adj[x]-seen: seen.add(y);q.append(y)
        G=[g for s,g in K if s==0];H=[g for s,g in K if s==1]
        U=T(G+[ip[p] for h in H for p in eps(h) if ip[p] not in eXs]);W=T(H+[psi[p] for g in G for p in eps(g) if psi[p] not in eYs])
        e=sum(len(adj[x]) for x in K)//2
        out.append((U,W,len(G),len(H),'none' if e==0 else 'cycle' if e>=len(K) else 'path' if e==len(K)-1 else 'other'))
    return out
def run(A,B,n):
    SA,SB=Sys(A,frozenset()),Sys(B,frozenset());st['pairs']+=1
    for a in isos(A,B,n):
        X,Y,psi=canon(A,B,a)
        if not X or not Y or any(shape(g) not in('T2','T3a') for g in X|Y) or hypstar(A,X)+hypstar(B,Y) or not isform(A,B,a,X,Y,psi): continue
        s=star(A,X) and star(B,Y);true=bprime(SA,SB,a)[0];pred=False;pm=False
        if s:
            pred=True
            for U,W,g,h,ty in closures(A,B,X,Y,psi):
                u=isunit(SA,U);w=isunit(SB,W);im=a.get(U)==W
                if not im or u!=w: st['PROBLEM closure']+=1;ex.append((A.W,A.y,B.W,B.y,U,W,u,w,im))
                pred&=u;pm|=ty!='none'
                st['closure',ty,'groups',g,h,'unit',u]+=1
                k=(ty,g,h,u)
                if ty!='none' and (k not in small or len(A.D)<small[k][0]): small[k]=(len(A.D),A.W,A.y,A.R,B.W,B.y,U,W)
        st['moves','(*)',s,'partial match',pm if s else None,'predicted',pred,'bprime',true]+=1
        if pred!=true: ex.append(('MISMATCH',A.W,A.y,B.W,B.y,X,Y,psi))
if len(sys.argv)>2:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>52: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            run(Diag(*P_[k[0]]),Diag(*P_[k[1]]),3)
else:
    random.seed(int(sys.argv[1]))
    while time.time()-t0<52:
        vals=random.sample(range(1,16),random.randint(2,5));L=[random.choice(vals) for _ in range(random.randint(6,11))];cl=[];i=0
        while i<len(L): n=random.choice((2,3,3));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2 or len(cl)<2: continue
        try: P=Diag(T(L),T(sum(c) for c in cl))
        except Exception: continue
        if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>200: continue
        run(P,P,8)
for k,v in sorted(st.items(),key=str): print(v,k)
print('exceptions',len(ex));[print(e) for e in ex[:3]]
for k,v in sorted(small.items(),key=str): print(k,v)
