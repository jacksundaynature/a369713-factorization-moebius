"""moves.md, Theorems 35.4 and 35.5: crit() against bprime() for ordinary systems and for the rewritten systems of all admissible* X,X' (all four shapes). testY.py seed [C]"""
import time,random,sys,pickle
from crit import *
from testP import adm
st=Counter();t0=time.time();ex=[]
def run(A,B,n):
    _,XA=adm(A);_,XB=adm(B)
    if len(XA)>8 or len(XB)>8: st['skipped']+=1;return
    SA={X:Sys(A,X) for X in XA};SB={X:Sys(B,X) for X in XB};st['pairs']+=1
    for a in isos(A,B,n):
        for X in XA:
            for Y in XB:
                b={SA[X].e[f]:SB[Y].e[a[f]] for f in A.D}
                u=bprime(SA[X],SB[Y],b);c=crit(SA[X],SB[Y],b)
                st['ordinary' if not X and not Y else 'rewritten','bprime',u[0],'crit',c[0],c[1]]+=1
                if u[0]!=c[0]: ex.append((A.W,A.y,B.W,B.y,sorted(X),sorted(Y),u,c))
if len(sys.argv)>2:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.Random(int(sys.argv[1])).shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>52: break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            run(Diag(*P_[k[0]]),Diag(*P_[k[1]]),4)
else:
    random.seed(int(sys.argv[1]))
    while time.time()-t0<52:
        vals=random.sample(range(1,14),random.randint(2,4));L=[random.choice(vals) for _ in range(random.randint(5,9))];cl=[];i=0
        while i<len(L): n=random.choice((2,2,3,3,4));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2: continue
        try: P=Diag(T(L),T(sum(c) for c in cl))
        except Exception: continue
        if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>150: continue
        run(P,P,8)
for k,v in sorted(st.items(),key=str): print(v,k)
print('disagreements',len(ex));[print(e) for e in ex[:4]]
