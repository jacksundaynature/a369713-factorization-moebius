"""moves.md, 36.15, item 5: one-sided (R), X'=empty, X contains g=uuuv, units allowed.   testAL.py seed seconds [C]
S1: no class other than g contains uu.  For each presentation: g common, separated, uv in another class; single (B')?  If g is separated with replaced pair Q and the
Theorem 5.2 map rho: A->Q (tried: all isomorphisms A->Q), is beta=alpha rho^-1: Q->B a gluing or a single (B') for some rho?
Also (T2): g=uuv common, overlapped by no other class: does the rewriting uu,uv keep the diagram?"""
import sys,time,random,pickle
from crit import *
from testP import adm
from repl2 import separated,typeG
random.seed(int(sys.argv[1]));LIM=float(sys.argv[2]);cen=len(sys.argv)>3;t0=time.time();st=Counter();e=frozenset();seen=set();ex={}
def theo(A,B,n,tag):
    XA=[X for X in adm(A)[1] if any(shape(g)=='T3b' for g in X)]
    if not XA or len(XA)>16: return
    S0,SB=Sys(A,e),Sys(B,e);SA={X:Sys(A,X) for X in XA};mem={}
    for a in isos(A,B,n):
        s=None;inv={v:k for k,v in a.items()}
        for X in XA:
            c=crit(SA[X],SB,{SA[X].e[f]:a[f] for f in A.D})
            if not c[0]: continue
            if s is None: s=crit(S0,SB,a)[0]
            un=[m for p in c[2] for m in p[0]]
            for g in (x for x in X if shape(x)=='T3b'):
                cn=Counter(g);u=next(x for x in cn if cn[x]==3);v=next(x for x in cn if cn[x]==1)
                if any(C!=g and Counter(C)[u]>1 for R in A.R for C in R): st[tag,'VIOLATION S1']+=1;print('S1',A.W,A.y,B.W,B.y,sorted(X),flush=True)
                com=all(g in R for R in A.R)
                cls={C for R in A.R for C in R};bad=[(t,m) for t in A.M if typeG(t,u,v,g) for m in A.M if not typeG(m,u,v,g) and sum(t)==sum(m)]
                kind='none' if not bad else 'only g and a class' if all(t==g and m in cls for t,m in bad) else 'OTHER'
                st['C2',tag,'units' if un else 'no units','g in units' if any(contains(m,(u,u)) for m in un) else 'g kernel',kind,'realizations>1',len(A.R)>1]+=1
                if kind=='OTHER': print('OTHER',A.W,A.y,A.R,B.W,B.y,sorted(X),bad,c[2],flush=True)
                if g not in mem:
                    Q=separated(A,g,u,v,3) if com else None
                    mem[g]=(Q,isos(A,Q,24) if Q else [],Sys(Q,e) if Q else None)
                Q,rh,SQ=mem[g];r='-'
                if Q:
                    r='neither'
                    for rho in rh:
                        k=crit(SQ,SB,{rho[f]:a[f] for f in A.D})
                        if k[0]: r='gluing' if not k[2] else "(B')";
                        if r=='gluing': break
                uv=any(contains(C,T((u,v))) for R in A.R for C in R if C!=g)
                key=(tag,'units' if un else 'no units','g in units' if any(contains(m,(u,u)) for m in un) else 'g kernel',"single (B')",s,'common',com,'uv elsewhere',uv,'separated',bool(Q),'rest',r,'realizations>1',len(A.R)>1)
                st[key]+=1
                if not s or r=='neither' or not com:
                    if key not in ex or len(A.D)<ex[key][0]: ex[key]=(len(A.D),A.W,A.y,A.R,B.W,B.y,sorted(X),c[2])
def mkD(W,y,lim):
    try: P=Diag(T(W),T(y))
    except Exception: return None
    if any(len(c)<2 for R in P.R for c in R) or any(sum(g) in P.W for g in P.M) or len(P.D)>lim: return None
    return P
if __name__=='__main__':
  if cen:
    S7=pickle.load(open('../../v27/census/stage2.pkl','rb'));random.shuffle(S7)
    for _,P_,res in S7:
        if time.time()-t0>LIM: break
        for k,v in res.items():
            if v==('gluing',) or v[0]==0: continue
            A,B=Diag(*P_[k[0]]),Diag(*P_[k[1]]);st['comparisons']+=1;theo(A,B,8,'C');theo(B,A,8,'C')
  else:
    while time.time()-t0<LIM:
        vals=random.sample(range(1,24),random.randint(3,6));u,v=vals[:2]
        a,b,c=(random.choice(vals+[random.randint(1,30)]) for _ in range(3));d=a+b-c;x=random.choice(vals)
        cl=[[u,u,u,v]];r=random.random()
        if r<.4 and d>0: cl+=[[u,v,a],[c,d]] if a+b==0 else [[a,b,x],[c,d]]
        elif r<.7:
            w=random.randint(1,40)
            if u+w>2 and random.random()<.7 and u+w-v>v: cl+=[[u,v,w],[v,u+w-v]]          # uvw, vz <-> uw, vvz  with v+z=u+w
        p,q=random.sample(vals,2);cl.append(random.choice(([p]*4,[p]*4+[q],[p]*5,[p,p,q],[p]*3+[q],[u,v],[p]*3)))
        if random.random()<.4: cl.append([u,v,random.choice(vals)])
        W=sum(cl,[]);y=[sum(z) for z in cl]
        if len(W)>16 or (T(W),T(y)) in seen: continue
        seen.add((T(W),T(y)));A=mkD(W,y,700)
        if A is None: continue
        st['presentations']+=1
        if all(T((u,u,u,v)) in R for R in A.R):
            y2=list(y);y2.remove(3*u+v);B=mkD(W+[u],y2+[2*u,2*u+v],700)
            if B and len(B.D)==len(A.D): theo(A,B,12,'R')
        for g in {C for R in A.R for C in R if shape(C)=='T2'}:
            if all(g in R for R in A.R) and not any(C!=g and sum((Counter(C)&Counter(g)).values())>1 for R in A.R for C in R) and all(R.count(g)==1 for R in A.R):
                a_=next(z for z in g if g.count(z)==2);y2=list(y);y2.remove(sum(g));B=mkD(W+[a_],y2+[2*a_,sum(g)-a_],700)
                ok=bool(B and len(B.D)==len(A.D) and len(B.fib)==len(A.fib) and isos(A,B,1));key=('T2 common, isolated','diagram kept',ok,'realizations>1',len(A.R)>1);st[key]+=1
                if not ok and (key not in ex or len(A.D)<ex[key][0]): ex[key]=(len(A.D),A.W,A.y,A.R,g)
  for k,n in sorted(st.items(),key=str): print(n,k)
  for k,x in ex.items(): print('EX',k,x)
