"""moves.md, Theorem 36.6.  g=uuuv with (C1) in A; a: A->B ANY isomorphism of diagrams.  If a<g> is not simple, a group m not of type g with the sum of a type-g group t
occurs only for t=g, m a class.  Control: the same count without an isomorphism with a<g> not simple.   testAN.py seed seconds [C].
As testAM.py, but maps A->A only (or A->census partner), and for (C2) without exception: does (C3) hold?"""
import sys,time,random,pickle
from crit import *
from repl2 import typeG,separated
from testAK import mkD
random.seed(int(sys.argv[1]));LIM=float(sys.argv[2]);cen=len(sys.argv)>3;t0=time.time();st=Counter();seen=set()
def cands(A):
    for g in set.intersection(*[set(R) for R in A.R]):
        c=Counter(g)
        if len(g)==4 and sorted(c.values())==[1,3]:
            u=next(x for x in c if c[x]==3);v=next(x for x in c if c[x]==1)
            if all(R.count(g)==1 and not any(C!=g and Counter(C)[u]>1 for C in R) for R in A.R): yield g,u,v
def kind(A,g,u,v):
    cls={C for R in A.R for C in R};b=[(t,m) for t in A.M if typeG(t,u,v,g) for m in A.M if not typeG(m,u,v,g) and sum(t)==sum(m)]
    return 'none' if not b else 'equal class' if all(t==g and m in cls for t,m in b) else 'OTHER t='+','.join(sorted({str(len(t))+('v' if v in t else '') for t,m in b}))
def go(A,Bs,n,tag):
    for g,u,v in cands(A):
        k=kind(A,g,u,v);ns=0;fl=0;tot=0
        for B in Bs:
            for a in isos(A,B,n):
                tot+=1
                if len(a[(g,)])>1: ns+=1;fl+=len(a[(T((u,u,v)),)])>1
        st[tag,'isomorphism with a<g> not simple' if ns else 'control',k,'realizations>1',len(A.R)>1]+=1
        if ns: st[tag,'maps with a<g> not simple']+=ns;st[tag,'of these a<uuv> not simple']+=fl
        if ns and k=='none':
            q=bool(separated(A,g,u,v,3));st[tag,'C1,C2 hold; C3',q,'realizations>1',len(A.R)>1]+=1
            if not q: print('C3 FAILS',A.W,A.y,A.R,g,flush=True)
        if not ns and k=='none':
            st[tag,'control: C1,C2 hold; C3',bool(separated(A,g,u,v,3)),'realizations>1',len(A.R)>1]+=1
        if ns and k.startswith('OTHER'): print('VIOLATION',A.W,A.y,g,k,flush=True)
if cen:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>LIM: break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);st['comparisons']+=1;go(A,[B],20,'C');go(B,[A],20,'C')
else:
    while time.time()-t0<LIM:
        vals=random.sample(range(1,16),random.randint(3,5));u,v=vals[:2];cl=[[u,u,u,v]];r=random.random()
        s=random.choice((2*u,3*u,2*u+v));rest=random.choice(([u,v],[v],[u]));
        if r<.6:      # a class (g-t)+m with sum(m)=sum(t)
            t,rest=random.choice(((2*u,[u,v]),(3*u,[v]),(2*u+v,[u])));z=random.randint(1,t-1);m=[z,t-z] if random.random()<.6 or t<6 else (lambda p:[p,p,t-2*p])(random.randint(1,(t-1)//2));cl.append(rest+m)
        for _ in range(random.randint(0,2)): cl.append([random.choice(vals) for _ in range(random.choice((2,2,3)))])
        if random.random()<.3: p,q=random.sample(range(17,40),2);cl.append(random.choice(([p,p,p,q],[p]*4,[p,p,q])))
        W=sum(cl,[]);y=[sum(z) for z in cl]
        if len(W)>15 or (T(W),T(y)) in seen: continue
        seen.add((T(W),T(y)));A=mkD(W,y,500)
        if A is None: continue
        st['presentations']+=1;y.remove(3*u+v);B=mkD(W+[u],y+[2*u,2*u+v],500);Bs=[A]+([] and [B] if B and len(B.D)==len(A.D) and len(B.fib)==len(A.fib) else [])
        go(A,Bs,12,'R')
for k,n in sorted(st.items(),key=str): print(n,k)
