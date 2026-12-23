"""Independent check of ANS-335: 2.2 (six exceptional classes), 3.6 (C5 claim), rank-eight products (BL, moved mark inside an ideal beside t)."""
import sys,time
from collections import Counter
from bl import *
EX={'Delta':((1,3,3,3,5),(6,9)),'C1':((1,1,1,3,3,3,5),(2,6,9)),'C2':((1,2,5,5,5,8,12),(10,13,15)),'C3':((1,1,3,3,3,5,7),(6,8,9)),'C4':((1,1,3,3,3,3,5),(4,6,9)),'C5':((1,3,3,3,3,3,5),(6,6,9))}
def run(A,B,name):
    n=Counter();bad=[];fs=[[B.ix[f[Z]] for Z in A.E] for f in isos(A.p,B.p)]
    adm=Counter()
    for g in fs:
        m=Counter();check(A,B,g,m,bad);n+=m
        if m['beta moving a mark']: adm[m['admissible']]+=1
    print(name,'|I|',len(A.E),'|D|',len(A.F),'reals',A.nreal,'Deltas',len(A.D),dict(n),'admissible per moving beta',dict(adm),'EXC',bad[:1],flush=True);return fs
for k,w in EX.items():
    A=Dg(*w);run(A,A,k)
A=Dg(*EX['C5']);z=T((3,3,3,1,5));p=A.p
one=[Z for Z in p.lev[3] if len(p.at[Z])==1];v=lambda f:T(list((Counter(A.W)-Counter(sum(f,()))).elements())+[sum(g) for g in f])
print('C5: rank-3 elements with one atom',one,' value of {ccc,cc}',v(((3,3,3),(3,3))))
Q=((3,)*4+(4,)*3+(5,),(8,9,12));D1=((1,3,3,3,5),(6,9));D2=((3,4,4,4,5),(8,12));F1=((1,)+(3,)*5+(5,),(6,6,9));F2=((1,)+(3,)*7+(5,),(6,6,6,9))
def prod(a,b,k=1000): return T([k*v for v in a[0]]+list(b[0])),T([k*v for v in a[1]]+list(b[1]))
QD1,QD2=Dg(*prod(Q,D1)),Dg(*prod(Q,D2))
run(QD1,QD1,'Q x Delta aut');run(QD1,QD2,'Q x Delta pair');run(QD2,QD2,"Q x Delta' aut")
# lead's (T1a) question: t in Q unprotected, R beside t containing {ccc,xe} of the Delta factor, beta moving that mark
A=QD1;p=A.p
for t in p.delta:
    c,x,e=p.normal(t)
    side=[R for R in (T(map(T,R)) for R in realiz(A.W,A.y)) if not((c,)*3 in R and T((x,e)) in R) and not((c,c) in R and T((c,x,e)) in R)]
    for s in p.delta:
        if s==t: continue
        d,u,w=p.normal(s);hit=[R for R in side if (d,)*3 in R and T((u,w)) in R]
        mv=sum(f[p.mark[s]]!=p.mark[f[s]] for f in isos(p,p));fx=sum(f[t]==t and f[p.mark[t]]==p.mark[t] and f[p.mark[s]]!=p.mark[f[s]] for f in isos(p,p))
        print('t',(c,x,e),'s',(d,u,w),'realizations beside t',len(side),'containing A_s',len(hit),hit[:1],'| automorphisms moving mark of s',mv,', of these fixing t and its mark',fx)
for nm,a,b in (('Delta x Delta',D1,D1),('F1 x Delta',F1,D1),('F1 x F1',F1,F1),('F2 x Delta',F2,D1)):
    T0=time.time();A=Dg(*prod(a,b));run(A,A,nm+' rank %d'%A.p.r);print('   %.0fs'%(time.time()-T0),flush=True)
B1=((1,1,9),(2,)) if 0 else ((1,4),(5,))
A=Dg(*prod(Q,B1));run(A,A,'Q x B1 rank %d'%A.p.r)
