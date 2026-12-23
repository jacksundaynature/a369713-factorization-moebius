"""moves.md, 34.23: all automorphisms left unexplained by testR.py (same generator, same seeds), with their form.
On every branch below a realization R the map is compared with the identity-on-atoms local automorphism.  testR2.py seed"""
import time,random,sys
from testR import *
from testP import adm
random.seed(int(sys.argv[1]));st=Counter();t0=time.time();rec=[]
while time.time()-t0<54:
    vals=random.sample(range(1,16),random.randint(3,5));u,v=vals[:2]
    L=[u,u,u,random.choice((u,v,v))]+[random.choice(vals) for _ in range(random.randint(3,6))];cl=[L[:4]];i=4
    while i<len(L): n=random.choice((2,3,3));cl.append(L[i:i+n]);i+=n
    if len(cl[-1])<2: continue
    try: P=Diag(T(L),T(sum(c) for c in cl))
    except Exception: continue
    if len(P.R)<2 or any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>120: continue
    _,XA=adm(P)
    if len(XA)>12: continue
    S={X:Sys(P,X) for X in XA};good=[t for G,t in flips(P) if isauto(P,t)];st['pairs']+=1
    for a in isos(P,P,8):
        if single(P,S,XA,a) is not None: continue
        comp=[{f:f for f in P.D}]
        for t in good: comp+=[{f:t[c[f]] for f in P.D} for c in comp]
        if any(single(P,S,XA,{f:a[c[f]] for f in P.D}) for c in comp[1:]): continue
        st['UNEXPLAINED']+=1
        five={c[0] for R in P.R for c in R if len(c)==5 and len(set(c))==1};four={c[0] for R in P.R for c in R if len(c)==4 and len(set(c))==1}
        z=[u for u in {x for x in P.W} if ((u,)*3,) in a and a[((u,)*3,)]==((u,u),(u,u)) and a[((u,u),(u,u))]==((u,)*3,)]
        st['uuu<->uu,uu for some u; u^5 a class; u^4 a class',bool(z),any(u in five for u in z),any(u in four for u in z)]+=1
        if not (z and any(u in five and u in four for u in z)): rec.append((len(P.D),P.W,P.y,P.R,{g:a[(g,)] for g in P.M if a[(g,)]!=(g,)}))
for k,v in sorted(st.items(),key=str): print(v,k)
for e in sorted(rec,key=lambda e:e[0])[:8]: print(e)
