"""Same tests for L pairs violating (*) WITH repeated values: identify one or two pairs of blocks in the known examples."""
import ex33
from ex33 import *
from lift import analyse
import ivl
class V:
    """value-level version of E"""
    def __init__(s,W,y,Rs):
        s.val=T(W);s.y=T(y);s.D=ivl.families(Rs);s.fib=defaultdict(set);s.real=Rs
        for z in s.D: s.fib[ivl.bracket(s.val,z)].add(z)
        s.q={z:Z for Z,f in s.fib.items() for z in f}
        s.L=all(len({T(a for g in z for a in g) for z in f})==1 for f in s.fib.values())
        s.M={g for z in s.D for g in z}
    interval=E.interval;simple=E.simple
def lifts(A,B,beta):
    if any(A.simple(Z)!=B.simple(beta[Z]) for Z in A.fib if Z!=A.val): return None
    psi={next(iter(f))[0]:next(iter(B.fib[beta[Z]]))[0] for Z,f in A.fib.items() if len(next(iter(f)))==1}
    if len(A.D)!=len(B.D): return False
    for z in A.D:
        w=T(psi[g] for g in z)
        if w not in B.D or B.q[w]!=beta[A.q[z]]: return False
    return True
ex33.lifts=lifts;ex33.bl=lambda g:g
def main():
    ex=[([22,9,13,27,26,20,4,21,25,3],[44,58,68])]+load(["out/ctrex7.txt","out/ctrex7b.txt","out/ctrex8.txt"])
    ex=[e for e in ex if len(e[0])<=10];k,K,secs=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);rng=random.Random(k);t0=time.time()
    tot=Counter();types=defaultdict(list);seen=set()
    while time.time()-t0<secs:
        v,y=rng.choice(ex);n=len(v);real,S=all_real(v,y)
        lab=list(range(n))
        for _ in range(rng.choice((1,1,2,3))):
            i,j=rng.sample(range(1,n),2);a,b=lab[i],lab[j];lab=[a if x==b else x for x in lab]
        ids=sorted(set(lab));m=len(ids);f={a:i for i,a in enumerate(ids)};pos=[f[a] for a in lab]
        key=(tuple(v),tuple(pos))
        if m==n or key in seen: continue
        seen.add(key);st=tot;st['tries']+=1
        rows=[];r0=sorted(real[0],key=lambda c:S[c])
        for R in real[1:]:
            for a,b in zip(sorted(R,key=lambda c:S[c]),r0):
                x=[0]*m
                for i in bl(a): x[pos[i]]+=1
                for i in bl(b): x[pos[i]]-=1
                rows.append(x)
        # reuse solve() with artificial 'realizations': same equations through letters
        piv=rref(rows,m);free=[i for i in range(m) if i not in piv]
        import numpy as np
        from scipy.optimize import linprog
        A=np.array([[float(c) for c in r] for r in piv.values()]).reshape(-1,m);pts=[]
        for _ in range(4):
            r=linprog([rng.uniform(-1,1) for _ in range(m)],A_eq=A if len(A) else None,b_eq=[0]*len(A) if len(A) else None,bounds=[(1,200)]*m,method="highs")
            if r.status!=0: break
            pts.append(r.x)
        if len(pts)<4: st['no positive']+=1;continue
        x={i:F(round(sum(p[i] for p in pts)*10007+rng.randint(0,900)),1) for i in free}
        u=[x[i] if i in x else -sum(piv[i][j]*x[j] for j in free) for i in range(m)];D=1
        for a in u: D=lcm(D,a.denominator)
        u=[int(a*D) for a in u]
        if min(u)<=0 or len(set(u))<m: st['forced coincidence']+=1;continue
        W=[u[p] for p in pos];yy=[sum(W[i] for i in bl(c)) for c in r0];r2,S2=all_real(W,yy)
        if len(r2)>4000: st['large']+=1;continue
        Rs={T(T(W[i] for i in bl(c)) for c in R) for R in r2}
        if len(Rs)>30: st['large']+=1;continue
        L=analyse(T(W),Rs)
        if not L[0]: st['not L']+=1;continue
        if not L[3]: st['L but (*) holds']+=1;continue
        A=V(W,yy,Rs);assert A.L
        t=tests(A);st['L, (*) fails']+=1
        for q,c in t.items(): st[q]+=c
        types[(tuple(len(l) for l in A.P.lev),T(Counter(A.P.colors().values()).items()))].append((A,T(W),T(yy)))
        if 'examples' not in st or st['examples']<3: st['examples']+=1;print("  ex",T(pos),"mult",sorted(Counter(pos).values())[-2:],"real",len(Rs),"interval",len(A.fib),dict(t),flush=True)
    for g in types.values():
        for (A,_,_),(B,_,_) in itertools.combinations(g[:6],2):
            b=next(isos(A.P,B.P,1),None)
            if b: tot['pairs isomorphic: lift %s, real %s'%(lifts(A,B,b),len(A.real)==len(B.real))]+=1
    print(k,"interval types",len(types),dict(tot),flush=True)
if __name__=="__main__":
    import threading
    sys.setrecursionlimit(100000);threading.stack_size(512<<20);th=threading.Thread(target=main);th.start();th.join()
