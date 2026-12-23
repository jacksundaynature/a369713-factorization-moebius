"""moves.md, Example 38.4: checks of the map A->B from the definitions, and the kind of the map."""
import pickle,time,lib,exBD as E
from itertools import combinations
from crit import *
lib.reals=lambda W,y:sorted(E.fastreals(W,y,50));t0=time.time();el=lambda:round(time.time()-t0,1)
(va,WA,yA),(vb,WB,yB)=[pickle.load(open('exDB_%s.pkl'%n,'rb')) for n in 'AB']
A,B=lib.Diag(WA,yA),lib.Diag(WB,yB);a=lambda c:T(va[l] for l in c);b=lambda c:T(vb[l] for l in c)
print('A',va,WA,yA,'\nB',vb,WB,yB)
print('sum-free',not {sum(m) for m in A.M}&set(WA),not {sum(m) for m in B.M}&set(WB),'reduced',not set(WA)&set(yA),not set(WB)&set(yB),'realizations',len(A.R),len(B.R),'families',len(A.D),len(B.D),'groups',len(A.M),len(B.M),el(),flush=True)
SA=[('ubk','pbk'),('ucl','pcl'),('uhm','phm'),('vgn','pgn'),('adi','qad'),('efj','efi')]
SA0=[('xya','XYa'),('xbc','Xbc'),('xde','Xde'),('xfg','Xfg'),('hij','Xhi'),('klmn','klmn')]
CA,CB=set(sum(A.R,())),set(sum(B.R,()));mp={}
for s,t in SA+SA0:
    assert a(s) in CA and b(t) in CB,(s,t)
    for k in range(2,len(s)+1):
        for I in combinations(range(len(s)),k):
            m,n=a([s[i] for i in I]),b([t[i] for i in I]);assert mp.get(m,n)==n;mp[m]=n
mp.update({a('uv'):b('pq'),a('uu'):b('pp'),a('uuv'):b('ppq')})
g,uuu,G=a('uuuv'),a('uuu'),a('xxxxy');ex={uuu:(b('pp'),)*2,g:(b('pp'),b('ppq'))}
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
print('bijection',len(set(f.values()))==len(A.D) and set(f.values())==set(B.D),el(),flush=True)
n=0;ok=True
for h in A.D:
    L=set(lcov(h));n+=len(L);ok&={f[x] for x in L}==set(lcov(f[h]))
print('covers',ok,n,el(),flush=True)
print('equivalence',{frozenset(f[h] for h in F) for F in fib(A)}==fib(B),'nontrivial fibres',[len(F) for F in fib(A) if len(F)>1],[len(F) for F in fib(B) if len(F)>1],el(),flush=True)
print('branches',[len(x) for x in A.B],[len(x) for x in B.B],'common part',A.B[0]&A.B[1],B.B[0]&B.B[1],flush=True)
X=frozenset({g,uuu});e=frozenset();S0,SB,SX=Sys(A,e),Sys(B,e),Sys(A,X)
print('X admissible*',hypstar(A,X)==[],"(B')",crit(S0,SB,f)[:2],"(R) with X={uuu,g}, X'=empty",crit(SX,SB,{SX.e[h]:f[h] for h in A.D})[:2],el())
print('realizations A',A.R,'\nrealizations B',B.R)
