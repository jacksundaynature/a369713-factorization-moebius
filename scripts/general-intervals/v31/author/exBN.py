"""moves.md, Example 37.3 and Theorem 37.4: the pair A,B (values from exBM_*.pkl).  Checks from the definitions: sum-free, realizations, bijection, covers, equivalence, kind of the map."""
import pickle,time,lib,exBD as E
from itertools import combinations
from crit import *
lib.reals=lambda W,y:sorted(E.fastreals(W,y,50))
t0=time.time()
(va,WA,yA),(vb,WB,yB)=[pickle.load(open('exBM_%s.pkl'%n,'rb')) for n in 'AB']
A,B=lib.Diag(WA,yA),lib.Diag(WB,yB);a=lambda c:T(va[l] for l in c);b=lambda c:T(vb[l] for l in c)
print('A',va,WA,yA,'\nB',vb,WB,yB,'\nsum-free',not {sum(m) for m in A.M}&set(WA),not {sum(m) for m in B.M}&set(WB),'realizations',len(A.R),len(B.R),'families',len(A.D),len(B.D),round(time.time()-t0,1),flush=True)
SA=[('uvz','pqz'),('uae','pae'),('ubf','pbf'),('cdh','pch'),('gmi','gmi'),('nrs','nrs'),('xab','Xab'),('xzc','Xzc'),('xeg','Xeg'),('xdn','Xfn'),('his','Xmr'),('yfrm','Yhis')]
CA,CB=set(sum(A.R,())),set(sum(B.R,()));mp={}
for s,t in SA:
    assert a(s) in CA and b(t) in CB,(s,t)
    for k in range(2,len(s)+1):
        for I in combinations(range(len(s)),k):
            m,n=a([s[i] for i in I]),b([t[i] for i in I]);assert mp.get(m,n)==n;mp[m]=n
mp.update({a('uu'):b('pp'),a('uuv'):b('ppq')})
g,uuu,q=a('uuuv'),a('uuu'),a('xxxxy');ex={uuu:(b('pp'),)*2,g:(b('pp'),b('ppq'))}
# local isomorphism below x^4 y -> below {XX,XXXY}, from the formula of general-intervals / P5, Theorem 5.2
F=lambda n,*s:T(n(c) for c in s)
loc={F(a):F(b),F(a,'xx'):F(b,'XX'),F(a,'xy'):F(b,'XY'),F(a,'xxx'):F(b,'XX','XX'),F(a,'xxy'):F(b,'XXY'),F(a,'xx','xx'):F(b,'XXX'),F(a,'xx','xy'):F(b,'XX','XY'),
     F(a,'xxx','xy'):F(b,'XX','XX','XY'),F(a,'xx','xxy'):F(b,'XXXY'),F(a,'xxxy'):F(b,'XX','XXY'),F(a,'xxxx'):F(b,'XX','XXX'),F(a,'xxxxy'):F(b,'XX','XXXY')}
low={va['x'],va['y']}
def al(f):
    k=T(m for m in f if len(m)>1 and set(m)<=low);o=list(loc[k])
    for m in f:
        if not set(m)<=low: o+=ex.get(m) or (mp[m],)
    return T(o)
f={h:al(h) for h in A.D};fib=lambda P:{frozenset(F) for F in P.fib.values()}
print('bijection',len(set(f.values()))==len(A.D) and set(f.values())==set(B.D),round(time.time()-t0,1),flush=True)
print('covers',all({f[x] for x in lcov(h)}==set(lcov(f[h])) for h in A.D),round(time.time()-t0,1),flush=True)
print('equivalence',{frozenset(f[h] for h in F) for F in fib(A)}==fib(B),'nontrivial fibres',[len(F) for F in fib(A) if len(F)>1],[len(F) for F in fib(B) if len(F)>1],round(time.time()-t0,1),flush=True)
X=frozenset({g,uuu});e=frozenset();print('common part below both realizations of A',A.B[0]&A.B[1],'X admissible*',hypstar(A,X)==[],flush=True)
S0,SB,SX=Sys(A,e),Sys(B,e),Sys(A,X)
print("single (B')",crit(S0,SB,f)[:2],"(R), X={uuu,g}, X'=empty",crit(SX,SB,{SX.e[h]:f[h] for h in A.D}),round(time.time()-t0,1))
