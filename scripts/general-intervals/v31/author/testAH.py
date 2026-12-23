"""moves.md, 36.2 and 36.3, shape T4a with units.  testAH.py seed seconds [C]
(L) Lemma: a isomorphism of diagrams, G class of a realization, G=m1+m2, sums of m1,m2 equal, G not zzzz: a({m1,m2}+k) has exactly one member more than a({G}+k).
    Control: the same count for splittings with different sums (there it may fail).
(T) one-sided (R), X'=empty, shapes T2,T3a,T4a, some T4a group with both expansion members kernel, units nonempty: single (B')?"""
import sys,time,random,pickle
from crit import *
from testP import adm
random.seed(int(sys.argv[1]));LIM=float(sys.argv[2]);cen=len(sys.argv)>3;t0=time.time();st=Counter();e=frozenset();seen=set()
def splits(G):
    n=len(G);o=set()
    for mask in range(1,2**n-1):
        a=T(G[i] for i in range(n) if mask>>i&1);b=T(G[i] for i in range(n) if not mask>>i&1)
        if len(a)>1 and len(b)>1: o.add(T((a,b)))
    return o
def lemma(A,a,tag):
    for G in {C for R in A.R for C in R if len(C)>3}:
        for s in splits(G):
            eq=sum(s[0])==sum(s[1]);z=len(set(G))==1
            for H in A.D:
                if G not in H: continue
                k=list(H);k.remove(G);h=T(k+list(s));d=len(a[h])-len(a[H])
                nt=any(len(a[(m,)])>1 for m in A.M)
                st[tag,'L','equal sums' if eq else 'different sums','zzzz' if z and len(G)==4 else 'other','map memberwise' if not nt else 'not memberwise','ok' if d==1 else 'DIFF']+=1
                if eq and d!=1 and not z: print('LEMMA FAILS',A.W,A.y,G,s,H,flush=True)
def theo(A,B,n,tag):
    XA=[X for X in adm(A)[1] if any(shape(g)=='T4a' for g in X) and all(shape(g) in('T2','T3a','T4a') for g in X)]
    if not XA or len(XA)>16: return
    S0,SB=Sys(A,e),Sys(B,e);SA={X:Sys(A,X) for X in XA}
    for a in isos(A,B,n):
        s=None
        for X in XA:
            c=crit(SA[X],SB,{SA[X].e[f]:a[f] for f in A.D})
            if not c[0]: continue
            un=[m for p in c[2] for m in p[0]];ker=any(shape(g)=='T4a' and not any(contains(m,g[:2]) for m in un) for g in X)
            if s is None: s=crit(S0,SB,a)[0]
            st[tag,'T','uu,uuu kernel' if ker else 'in units','units' if un else 'no units',"single (B')",s,'realizations>1',len(A.R)>1]+=1
            if not s: print('THEOREM FAILS',A.W,A.y,B.W,B.y,sorted(X),c[2],flush=True)
def mkD(W,y,lim):
    try: P=Diag(T(W),T(y))
    except Exception: return None
    if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>lim: return None
    return P
if cen:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>LIM: break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);st['pairs']+=1
            for a in isos(A,B,3): lemma(A,a,'C')
            theo(A,B,4,'C');theo(B,A,4,'C')
else:
    while time.time()-t0<LIM:
        vals=random.sample(range(1,24),random.randint(3,6));u=vals[0]
        a,b,c=(random.choice(vals+[random.randint(1,30)]) for _ in range(3));d=a+b-c;x=random.choice(vals)
        cl=[[u]*4]
        r=random.random()
        if r<.45 and d>0: cl+=[[a,b,x],[c,d]]
        elif r<.7 and d>0: cl+=[[a,b,c,d]]
        p,q=random.sample(vals,2);cl.append(random.choice(([p]*4,[p]*4+[q],[p]*5,[p,p,q],[p,q],[p]*3+[q])))
        if random.random()<.4: cl.append([random.choice(vals) for _ in range(2)])
        W=sum(cl,[]);y=[sum(z) for z in cl]
        if len(W)>15 or (T(W),T(y)) in seen: continue
        seen.add((T(W),T(y)));A=mkD(W,y,400)
        if A is None: continue
        st['presentations']+=1
        for m in isos(A,A,6): lemma(A,m,'R')
        if all((u,)*4 in R for R in A.R):
            y.remove(4*u);B=mkD(W+[u],y+[2*u,3*u],400)
            if B and len(B.D)==len(A.D): theo(A,B,12,'R')
for k,n in sorted(st.items(),key=str): print(n,k)
