"""Direct test of the L-extension of 9.84 where it was untested: L pairs violating (*) that contain an unprotected Delta core
c^3 x e whose mark can move.  W = W1 + c^3xe, y = y1 + {2c,3c}; W1 a known (*)-violating example, core letters shared with W1 at random.
Everything from the definitions: realizations by exhaustive search, D, the interval as D/~, covers by splitting a member.
A lift is computed rank by rank: alpha(z) must be the member of the fibre of beta(q z) with lower covers alpha(LC z) (all of D is checked)."""
import sys,time,random,itertools,pickle
from fractions import Fraction as F
from math import lcm
from collections import Counter,defaultdict
import numpy as np
from scipy.optimize import linprog
from ctrex import rref
from pairs import T,groups
from ivl import families,bracket,rankf,isos,P as Ivl
from ex33 import load,all_real,bl
from lift import analyse
def reals(W,y,cap=400):
    """all partitions of the multiset W into classes with sums y (as sorted tuples), exhaustive"""
    out=set();y=sorted(y)
    def rec(rem,ys,cur):
        if len(out)>cap: return
        if not ys:
            if not rem: out.add(T(cur))
            return
        a,rest=rem[-1],rem[:-1]                 # class of the largest remaining entry
        for s in sorted(set(ys)):
            if s<a: continue
            ys2=list(ys);ys2.remove(s)
            seen=set()
            def pick(i,need,c):
                if need==0:
                    k=T(c)
                    if k not in seen:
                        seen.add(k);r=list(rest)
                        for v in c: r.remove(v)
                        rec(tuple(r),ys2,cur+[T(k+(a,))])
                    return
                for j in range(i,len(rest)):
                    if j>i and rest[j]==rest[j-1]: continue
                    if rest[j]>need: break
                    pick(j+1,need-rest[j],c+(rest[j],))
            pick(0,s-a,())
    rec(T(W),y,[]);return out
def split(g):
    out=set()
    for k in range(1,len(g)//2+1):
        for ix in itertools.combinations(range(len(g)),k):
            a=tuple(g[i] for i in ix);b=tuple(g[i] for i in range(len(g)) if i not in ix)
            out.add(tuple(h for h in (a,b) if len(h)>1))
    return out
class X:
    def __init__(s,W,y,Rs):
        s.W,s.y,s.Rs=T(W),T(y),Rs;s.D=families(Rs);s.q={z:bracket(s.W,z) for z in s.D};s.rkf={z:rankf(z) for z in s.D}
        s.LC={}
        for z in s.D:
            o=set()
            for i in range(len(z)):
                for h in split(z[i]): o.add(T(z[:i]+z[i+1:]+h))
            assert o<=s.D;s.LC[z]=frozenset(o)
        s.fib=defaultdict(list)
        for z in s.D: s.fib[s.q[z]].append(z)
        r=max(s.rkf.values());s.rk={Z:s.rkf[f[0]] for Z,f in s.fib.items()};s.lev=[sorted(Z for Z in s.rk if s.rk[Z]==i) for i in range(r+1)]
        s.lc={Z:frozenset(s.q[u] for z in f for u in s.LC[z]) for Z,f in s.fib.items()}
        s.uc=defaultdict(set)
        for V in s.lc:
            for Z in s.lc[V]: s.uc[Z].add(V)
        s.at={}
        for L in s.lev:
            for Z in L: s.at[Z]=frozenset() if s.rk[Z]==0 else frozenset([Z]) if s.rk[Z]==1 else frozenset().union(*[s.at[V] for V in s.lc[Z]])
        s.L=all(len({T(v for g in z for v in g) for z in f})==1 for f in s.fib.values())
        s.up={}
        s.marks={}                              # Delta elements: t -> (mark atom, core)
        for Z in (s.lev[3] if r>=3 else ()):
            for z in s.fib[Z]:
                if len(z)==2:
                    for a,b in (z,z[::-1]):
                        if len(a)==3 and a[0]==a[2] and len(b)==2 and sum(b)==2*a[0] and b[0]!=b[1]: s.marks[Z]=(s.q[(b,)],a[0],b)
    colors=Ivl.colors
def unprot(A,Z):
    """(U1)-(U3) read in D"""
    _,c,(x,e)=A.marks[Z];At=T(((c,)*3,(x,e)));Bt=T(((c,c),T((c,x,e))))
    if (T((c,c,x,e)),) in A.D: return False
    for f in A.D:
        if A.rkf[f]==4 and (At in A.LC[f] or Bt in A.LC[f]):
            if len(f)!=3: return False
            base=At if At in A.LC[f] else Bt;r=list(f)
            for g in base: r.remove(g)
            if sum(r[0])==2*c and r[0]!=(c,c): return False
    return True
def lift(A,B,beta):
    al={}
    for z in sorted(A.D,key=A.rkf.get):
        want=frozenset(al[u] for u in A.LC[z]);c=[w for w in B.fib[beta[A.q[z]]] if B.LC[w]==want]
        assert len(c)<=1
        if not c: return False
        al[z]=c[0]
    return len(set(al.values()))==len(B.D)
def moved(A,B,beta): return [t for t in A.marks if beta[A.marks[t][0]]!=B.marks[beta[t]][0]]
def packs_real(R,fam):
    return any(True for _ in [0]) if False else (lambda c:all(c[g]>=k for g,k in Counter(fam).items()))(Counter(R))
def twist(A,t,b):
    """exchange twist at t of mark and b; returns (map or None if not well defined, is automorphism?)"""
    m,c,(x,e)=A.marks[t];At=T(((c,)*3,(x,e)));Bt=T(((c,c),T((c,x,e))))
    o=x if b==A.q[(T((c,e)),)] else e            # b = pair without o
    o2=e if o==x else x                          # mark {x,e} -> {c,o2}: content o -> c
    subs=[z for z in A.D if A.rk[A.q[z]]<=3 and A.q[z] in down(A,t)]
    res=[T([v for v in ()])]
    img={}
    for R in A.Rs:
        cr=Counter(R)
        for base in (At,Bt):
            if any(cr[g]<k for g,k in Counter(base).items()): continue
            r=list(R)
            for g in base: r.remove(g)
            for f0 in families([tuple(r)]):
                for a in subs:
                    if not under(a,base): continue
                    u=A.q[T(a+f0)]
                    sg=T({T((x,e)):T((c,o2)),T((c,o2)):T((x,e))}.get(g,g) for g in a)
                    if any(len(g)==3 for g in a): sg=a
                    if sg not in A.D: v=None
                    else: v=(sg,f0)
                    val=bracket(A.W,sg+f0) if v and fits(A.W,sg+f0) else None
                    if val is None or val not in A.rk: return None,False
                    if img.setdefault(u,val)!=val: return None,False
    tau={Z:img.get(Z,Z) for Z in A.rk}
    if len(set(tau.values()))!=len(tau): return tau,False
    return tau,all(frozenset(tau[u] for u in A.lc[Z])==A.lc[tau[Z]] for Z in A.rk)
def fits(W,z): return not Counter(v for g in z for v in g)-Counter(W)
def under(a,base): return a in families([base])
def down(A,Z):
    ds={Z};st=[Z]
    while st:
        for V in A.lc[st.pop()]:
            if V not in ds: ds.add(V);st.append(V)
    return ds
def correct(A,B,beta,st):
    """Theorem 9.67 for L: correct the marks one by one by exchange twists, then lift"""
    k=0
    while True:
        mv=moved(A,B,beta)
        if not mv: break
        t=mv[0]
        if not unprot(A,t): st['VIOLATION protected mark moved']+=1;return False
        inv={v:u for u,v in beta.items()};b=inv[B.marks[beta[t]][0]]
        tau,ok=twist(A,t,b)
        if not ok: st['VIOLATION twist not automorphism']+=1;return False
        beta={Z:beta[tau[Z]] for Z in A.rk};m2=moved(A,B,beta)
        if t in m2 or len(m2)!=len(mv)-1: st['VIOLATION twist changes other marks']+=1;return False
        k+=1
    st['marks corrected: %d'%k]+=1;ok=lift(A,B,beta);st['final lift %s'%ok]+=1;return ok
def make(rng,ex,extra):
    v,y=rng.choice(ex);n=len(v);real,S=all_real(v,y)
    # letters: 0..n-1 of W1; core letters c,x,e = n,n+1,n+2 possibly identified with letters of W1 (or two letters of W1 identified)
    lab=list(range(n+3))
    for k in range(3):
        if rng.random()<.45: lab[n+k]=rng.randrange(n)
    if len({lab[n],lab[n+1],lab[n+2]})<3: return None
    if rng.random()<.3:
        i,j=rng.sample(range(1,n),2);lab=[lab[i] if a==lab[j] else a for a in lab]
    ids=sorted(set(lab));m=len(ids);pos=[ids.index(a) for a in lab];c,x,e=pos[n:]
    if len({c,x,e})<3: return None
    rows=[];r0=sorted(real[0],key=lambda g:S[g])
    for R in real[1:]:
        for a,b in zip(sorted(R,key=lambda g:S[g]),r0):
            q=[0]*m
            for i in bl(a): q[pos[i]]+=1
            for i in bl(b): q[pos[i]]-=1
            rows.append(q)
    q=[0]*m;q[x]+=1;q[e]+=1;q[c]-=2;rows.append(q)
    allpos=pos[:n]+[c,c,c,x,e]
    if extra<0:                                # exchange relation c+x = sigma(U), U inside a class of W1: new realizations beside t
        for _ in range(-extra):
            G=bl(rng.choice(real[rng.randrange(len(real))]));U=rng.sample(G,min(len(G),rng.choice((2,2,3))));q=[0]*m
            for i in U: q[pos[i]]+=1
            q[c]-=1;q[x]-=1;rows.append(q)
    for _ in range(max(extra,0)):              # a random extra coincidence between two small groups
        g=rng.sample(allpos,rng.choice((2,2,3)));h=rng.sample(allpos,2);q=[0]*m
        for i in g: q[i]+=1
        for i in h: q[i]-=1
        rows.append(q)
    piv=rref(rows,m);free=[i for i in range(m) if i not in piv]
    M=np.array([[float(a) for a in r] for r in piv.values()]).reshape(-1,m);pts=[]
    for _ in range(4):
        r=linprog([rng.uniform(-1,1) for _ in range(m)],A_eq=M,b_eq=[0]*len(M),bounds=[(1,200)]*m,method="highs")
        if r.status!=0: return None
        pts.append(r.x)
    xx={i:F(round(sum(p[i] for p in pts)*10007+rng.randint(0,900)),1) for i in free}
    u=[xx[i] if i in xx else -sum(piv[i][j]*xx[j] for j in free) for i in range(m)];d=1
    for a in u: d=lcm(d,a.denominator)
    u=[int(a*d) for a in u]
    if min(u)<=0 or len(set(u))<m: return None
    W=[u[p] for p in allpos];y1=[sum(u[pos[i]] for i in bl(g)) for g in r0]
    return T(W),T(y1+[2*u[c],3*u[c]]),(u[c],u[x],u[e]),tuple(T(Counter(pos[:n]).values())),tuple(p in pos[:n] for p in (c,x,e))
def main():
    k,secs,maxP,extra=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]);rng=random.Random(k);t0=time.time()
    ex=[([22,9,13,27,26,20,4,21,25,3],[44,58,68])]+load(["out/ctrex7.txt","out/ctrex7b.txt","out/ctrex8.txt"]);ex=[e for e in ex if len(e[0])<=10]
    st=Counter();bank=defaultdict(list)
    while time.time()-t0<secs:
        g=make(rng,ex,extra)
        if not g: st['no values']+=1;continue
        W,y,core,mult,sh=g;st['tries']+=1
        Rs=reals(W,y,60)
        if len(Rs)>60: st['many realizations']+=1;continue
        if extra<0:
            c0,x0,e0=core;hasAB=[all(Counter(R)[g] for g in B) for R in Rs for B in [T(((c0,)*3,T((x0,e0)))) ]];hasB=[Counter(R)[(c0,c0)] and Counter(R)[T((c0,x0,e0))] for R in Rs]
            if all(a or b for a,b in zip(hasAB,hasB)): st['nothing beside t']+=1;continue
        L=analyse(W,Rs)
        if not L[0]: st['not L']+=1;continue
        if not L[3]: st['L, (*) holds']+=1;continue
        A=X(W,y,Rs);assert A.L
        if len(A.rk)>maxP: st['too large']+=1;continue
        un=[t for t in A.marks if unprot(A,t)];st['L, (*) fails']+=1;st['unprotected marks']+=len(un);st['protected marks']+=len(A.marks)-len(un)
        na=0;ms=0
        for b in isos(A,A):
            na+=1;mv=moved(A,A,b)
            if mv:
                ms+=1;assert not lift(A,A,b)
                correct(A,A,b,st);st['aut moving a mark']+=1
            else: st['aut moving no mark, lift %s'%lift(A,A,b)]+=1
            if na>=24: break
        key=(tuple(map(len,A.lev)),T(Counter(A.colors().values()).items()));bank[key].append(A)
        print(k,"shared c,x,e",sh,"rank",len(A.lev)-1,"real",len(Rs),"D",len(A.D),"interval",len(A.rk),"unprot",len(un),"aut",na,"moving",ms,round(time.time()-t0),flush=True)
        for B in bank[key][-4:-1]:
            b=next(isos(A,B,1),None)
            if b is None: st['same invariant, not isomorphic']+=1;continue
            if any(t not in A.marks or b[t] not in B.marks for t in A.marks): st['VIOLATION Delta set']+=1;continue
            r=correct(A,B,b,st);st['pair isomorphic, same Q %s'%r]+=1
    print(k,"TOTAL",dict(st),flush=True)
    pickle.dump([(A.W,A.y) for g in bank.values() for A in g],open("out/mark353_%d_%d.pkl"%(k,extra),"wb"))
if __name__=="__main__":
    import threading
    sys.setrecursionlimit(200000);threading.stack_size(512<<20);th=threading.Thread(target=main);th.start();th.join()
