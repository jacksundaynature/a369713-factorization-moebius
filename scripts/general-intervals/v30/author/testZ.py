"""moves.md, 35.14 and 35.15: one-sided presentations (X'=empty, X nonempty) with a group of shape T3b or T4a: is the map a single (B')?
Census in both directions, and random pairs A with the expansion written down explicitly is not possible in general, so random pairs of small
presentations with isomorphic diagrams are found by hashing.  testZ.py seed [C]"""
import time,random,sys,pickle
from collections import defaultdict
from crit import *
from testP import adm
st=Counter();t0=time.time();ex=[];LIM=52
def run(A,B,n,tag):
    _,XA=adm(A)
    XA=[X for X in XA if X and any(shape(g) in('T3b','T4a') for g in X)]
    if not XA or len(XA)>40: return
    e=frozenset();SB=Sys(B,e);S0=Sys(A,e);SA={}
    for a in isos(A,B,n):
        s=None
        for X in XA:
            if X not in SA: SA[X]=Sys(A,X)
            b={SA[X].e[f]:a[f] for f in A.D}
            simple=all(len(b[(g,)])==1 for g in SA[X].M) and all(len(k)==1 for k,v in b.items() if len(v)==1)
            c=(True,) if simple else crit(SA[X],SB,b)
            if not c[0]: continue
            if s is None: s=crit(S0,SB,a)
            sh=''.join(sorted({shape(g) for g in X}))
            st[tag,sh,'without units' if simple else 'with units','single (B\')',s[0],s[1],'realizations>1',len(A.R)>1]+=1
            if not s[0]: ex.append((len(A.D),A.W,A.y,A.R,B.W,B.y,B.R,sorted(X),simple,s[1]))
if len(sys.argv)>2:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>LIM: st['stopped']+=1;break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);st['pairs']+=1
            run(A,B,4,'C');run(B,A,4,'C')
else:
    random.seed(int(sys.argv[1]));H=defaultdict(list);seen=set()
    while time.time()-t0<LIM:
        k=random.choice((3,4,4,5));vals=random.sample(range(1,14),random.randint(2,5));u=vals[0]
        L=[u]*k+[random.choice(vals) for _ in range(random.randint(2,7))];cl=[L[:k]] if k<5 else [L[:2],L[2:5]];i=k
        if k<=4 and random.random()<.5 and k==3: cl=[L[:4]];i=4
        while i<len(L): n=random.choice((2,2,3));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2: continue
        W,y=T(L),T(sum(c) for c in cl)
        if (W,y) in seen: continue
        seen.add((W,y))
        try: P=Diag(W,y)
        except Exception: continue
        if any(len(c)<2 for R in P.R for c in R) or len(P.D)>150: continue
        key=(len(P.D),len(P.R),tuple(sorted(Counter(rank(f) for f in P.D).items())),tuple(sorted(Counter(len(v) for v in P.fib.values()).items())))
        for Q in H[key][-12:]: run(P,Q,3,'L');run(Q,P,3,'L')
        H[key].append(P);st['presentations']+=1
for k,v in sorted(st.items(),key=str): print(v,k)
print('not (B\')',len(ex))
for e in sorted(ex,key=lambda e:(e[0],len(e[1])))[:4]: print(e)
