"""moves.md, 34.23: flip uuu <-> {uu,uu} below G=uuuu.  (F1) a class containing uuu is G; (F2) if G in R, other classes of R contain u at most once;
(F3) if G not in R, at most one class of R contains u twice.   testF4.py C seed | L seed"""
import pickle,time,random,sys
from combo import *
from testP import adm
st=Counter();t0=time.time();ex={}
def flip4(f,u):
    c=Counter(f);a=(u,)*3;d=(u,)*2
    if c[a]: c[a]-=1;c[d]+=2
    elif c[d]>=2: c[a]+=1;c[d]-=2
    return T(c.elements())
def test(P,tag):
    for G in {c for R in P.R for c in R if shape(c)=='T4a'}:
        u=G[0];ok=True
        for R in P.R:
            n=sum(c.count(u)>=2 for c in R)
            if n>1 or any(c.count(u)>=3 and c!=G for c in R): ok=False
        if not ok: continue
        t={f:flip4(f,u) for f in P.D};RR=set(P.R)
        bij=all(x in P.D for x in t.values()) and len(set(t.values()))==len(t)
        order=bij and all({t[h] for h in lcov(f) if h in P.D}=={h for h in lcov(t[f]) if h in P.D} for f in P.D)
        eq=bij and all(len({P.val[t[f]] for f in fs if f not in RR})<=1 for fs in P.fib.values())
        real=all((f in RR)==(t[f] in RR) for f in t)
        un=isunit(Sys(P,frozenset()),(G,));oth=any(G not in R and any(c.count(u)>=2 for c in R) for R in P.R)
        key=(tag,'order',order,'real',real,'equiv',eq,'{G} unit',un,'uu elsewhere',oth)
        st[key]+=1
        if key not in ex or len(P.D)<ex[key][0]:
            r=None
            if order and eq and len(P.D)<400:
                _,XA=adm(P);S={X:Sys(P,X) for X in XA}
                r=sum(bprime(S[X],S[Y],{S[X].e[f]:S[Y].e[t[f]] for f in P.D})[0] for X in XA for Y in XA)
            ex[key]=(len(P.D),P.W,P.y,G,P.R,'(R) presentations',r)
if __name__=='__main__':
    random.seed(int(sys.argv[2]))
    if sys.argv[1]=='C':
        S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
        for g,P_,res in S7:
            if time.time()-t0>55: st['stopped']+=1;break
            for W,y in P_.values(): st['pairs']+=1;test(Diag(W,y),'C')
    else:
        while time.time()-t0<50:
            vals=random.sample(range(1,16),random.randint(3,5));u=vals[0]
            L=[u]*4+[random.choice(vals[1:]) for _ in range(random.randint(3,7))];cl=[L[:4]];i=4
            while i<len(L): n=random.choice((2,3,3));cl.append(L[i:i+n]);i+=n
            if len(cl[-1])<2: continue
            try: P=Diag(T(L),T(sum(c) for c in cl))
            except Exception: continue
            if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>600: continue
            st['pairs']+=1;test(P,'L')
    for k,v in sorted(st.items(),key=str): print(v,k)
    for k,v in ex.items(): print(k,'\n    ',v)
