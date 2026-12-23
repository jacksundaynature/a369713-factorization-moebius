"""moves.md, 34.17 to 34.20: the flip of uuv and {uu,uv} below a class G=uuuv.  (T1) every class containing uv is G; (T2) if G in R, every other class of R contains u at most once.
Is tau an automorphism of the diagram (order, equivalence, realizations)?  Is {G} a unit?   testT.py C seed | L seed"""
import pickle,time,random,sys
from combo import *
st=Counter();t0=time.time();ex={}
def flip(f,u,v):
    c=Counter(f);a=T((u,u,v));b=T((u,v));d=(u,u)
    if c[a]: c[a]-=1;c[d]+=1;c[b]+=1
    elif c[d] and c[b]: c[a]+=1;c[d]-=1;c[b]-=1
    return T(c.elements())
def test(P,tag):
    for G in {c for R in P.R for c in R if shape(c)=='T3b'}:
        u=uval(G);v=[x for x in G if x!=u][0];p=T((u,v))
        if not all(c==G for R in P.R for c in R if contains(c,p)): continue
        if not all(sum(c.count(u)>=2 for c in R)==1 for R in P.R if G in R): continue
        t={f:flip(f,u,v) for f in P.D};RR=set(P.R)
        bij=all(x in P.D for x in t.values()) and len(set(t.values()))==len(t)
        order=bij and all({t[h] for h in lcov(f) if h in P.D}=={h for h in lcov(t[f]) if h in P.D} for f in P.D)
        real=all((f in RR)==(t[f] in RR) for f in t)
        eq=bij and all(len({P.val[t[f]] for f in fs if f not in RR})<=1 for fs in P.fib.values())
        S=Sys(P,frozenset());un=isunit(S,(G,))
        key=(tag,'bijection',bij,'order',order,'real',real,'equivalence',eq,'{G} unit',un,'G common',all(G in R for R in P.R));st[key]+=1
        if key not in ex or len(P.D)<ex[key][0]: ex[key]=(len(P.D),P.W,P.y,G,P.R)
random.seed(int(sys.argv[2]))
if sys.argv[1]=='C':
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
    for g,P_,res in S7:
        if time.time()-t0>55: st['stopped']+=1;break
        for W,y in P_.values(): st['pairs']+=1;test(Diag(W,y),'C')
else:
    while time.time()-t0<55:
        vals=random.sample(range(1,20),random.randint(3,5));u,v=vals[:2]
        L=[u,u,u,v]+[random.choice(vals) for _ in range(random.randint(3,6))];cl=[L[:4]];i=4
        while i<len(L): n=random.choice((2,3,3));cl.append(L[i:i+n]);i+=n
        if len(cl[-1])<2: continue
        try: P=Diag(T(L),T(sum(c) for c in cl))
        except Exception: continue
        if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>600: continue
        st['pairs']+=1;test(P,'L')
for k,v in sorted(st.items(),key=str): print(v,k)
for k,v in ex.items(): print(k,'\n    ',v)
