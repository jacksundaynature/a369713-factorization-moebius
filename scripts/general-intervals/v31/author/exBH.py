"""moves.md, Example 37.2: definitions-only check of the map A->B (own code for the map; crit for the kind of move)."""
import pickle,time
from crit import *
from testP import adm
from itertools import product
t0=time.time()
(va,WA,yA),(vb,WB,yB)=pickle.load(open('exBG.pkl','rb'))
A,B=Diag(WA,yA),Diag(WB,yB);a=lambda c:T(va[l] for l in c);b=lambda c:T(vb[l] for l in c)
print('A',WA,yA,'\nB',WB,yB,'\nsum-free',not {sum(m) for m in A.M}&set(WA),not {sum(m) for m in B.M}&set(WB),'realizations',len(A.R),len(B.R),'families',len(A.D),len(B.D))
SA=[('uvzk','pqzk'),('uae','pae'),('ubf','pbf'),('cdh','pch'),('xab','Xab'),('xec','Xzc'),('yzd','Xfh'),('kfh','Yek')]
mp={}
for s,t in SA:
    s_=a(s);t_=b(t);assert s_ in set(sum(A.R,())) and t_ in set(sum(B.R,())),(s,t)
    for k in range(2,len(s)+1):
        for I in combinations(range(len(s)),k):
            m,n=a([s[i] for i in I]),b([t[i] for i in I]);assert mp.get(m,n)==n;mp[m]=n
mp.update({a('uu'):b('pp'),a('uuv'):b('ppq'),a('xx'):b('XX'),a('xy'):b('XY')})
g,uuu,xxy=a('uuuv'),a('uuu'),a('xxy')
ex={uuu:(b('pp'),)*2,g:(b('pp'),b('ppq')),xxy:(b('XX'),b('XY'))}
f={h:T(sum((ex.get(m) or (mp[m],) for m in h),())) for h in A.D}
fib=lambda P:{frozenset(F) for F in P.fib.values()}
print('bijection',set(f.values())==set(B.D),'covers',all({f[x] for x in lcov(h)}==set(lcov(f[h])) for h in A.D),'equivalence',{frozenset(f[h] for h in F) for F in fib(A)}==fib(B),round(time.time()-t0,1),flush=True)
X=frozenset({g,uuu,xxy});e=frozenset();S0,SB,SX=Sys(A,e),Sys(B,e),Sys(A,X)
print('g in realizations',[g in R for R in A.R],'X admissible*',hypstar(A,X)==[])
print("single (B')",crit(S0,SB,f)[:2],'(R), X, X\'=empty, units:',crit(SX,SB,{SX.e[h]:f[h] for h in A.D}))
print('common classes',set(A.R[0])&set(A.R[1]),set(B.R[0])&set(B.R[1]),'groups www or wwwx in B',[m for m in B.M if max(Counter(m).values())>2],round(time.time()-t0,1))
