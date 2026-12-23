"""Direct tests on L pairs that violate (*): conclusions of 3.3, 3.5, 4.1; all automorphisms: simple-preserving? lift to D?;
other presentations: random relabelings of one or two realizations (no sum-free or gluing condition), same interval => diagrams?"""
import sys,re,random,time
from partner import *
from ivl import P as Ivl,isos
from pairs import T
class E:
    def __init__(s,val,y,real,S):
        s.val=val;s.n=len(val);s.y=T(y);s.real=[frozenset(R) for R in real];s.fib=defaultdict(set)
        for R in real:
            for combo in itertools.product(*[subfam(c) for c in R]):
                z=tuple(sorted(g for q in combo for g in q));C=0
                for g in z:C|=g
                s.fib[T([v for i,v in enumerate(val) if not C>>i&1]+[S[g] for g in z])].add(z)
        s.L=all(len({sum(z) for z in f})==1 for f in s.fib.values())
        s.D={z for f in s.fib.values() for z in f}
        s.q={z:Z for Z,f in s.fib.items() for z in f}
    def interval(s):
        s.P=Ivl(s.val,s.y);assert set(s.P.rk)==set(s.fib);return s.P
    def simple(s,Z): return len(next(iter(s.fib[Z])))==1
class Down:
    """down-set of Z as an object usable by ivl.isos"""
    def __init__(s,p,Z):
        ds={Z};st=[Z]
        while st:
            for V in p.lc[st.pop()]:
                if V not in ds: ds.add(V);st.append(V)
        r=p.rk[Z];s.lev=[sorted(V for V in ds if p.rk[V]==i) for i in range(r+1)];s.rk={V:p.rk[V] for V in ds}
        s.lc={V:p.lc[V] for V in ds};s.uc={V:p.uc[V]&ds for V in ds};s.at={V:p.at[V] for V in ds}
    colors=Ivl.colors
def lifts(A,B,beta):
    """beta: A.P->B.P. None if beta or its inverse moves a simple element to a non-simple one; else does g->beta(g) lift to D?"""
    if any(A.simple(Z)!=B.simple(beta[Z]) for Z in A.fib if Z!=T(A.val)): return None
    psi={z[0]:next(iter(B.fib[beta[Z]]))[0] for Z,f in A.fib.items() if len(next(iter(f)))==1 for z in f}
    if len(A.D)!=len(B.D): return False
    for z in A.D:
        w=tuple(sorted(psi[g] for g in z))
        if w not in B.D or B.q[w]!=beta[A.q[z]]: return False
    return True
def tests(A):
    p=A.interval();st=Counter();G=defaultdict(list)
    for Z in p.rk:
        if p.rk[Z]>=2: G[p.lc[Z]].append(Z)
    for g in G.values():
        for a,b in itertools.combinations(g,2):
            sa,sb=A.simple(a),A.simple(b)
            st['3.3 VIOLATION' if not sa and not sb else '3.5 same LC, a simple one']+=1
    lv=defaultdict(list)
    for Z in p.rk:
        if p.rk[Z]>=2: 
            d=Down(p,Z);lv[(tuple(map(len,d.lev)),T(Counter(d.colors().values()).items()))].append((A.simple(Z),Z,d))
    for g in lv.values():
        s=[x for x in g if x[0]];ns=[x for x in g if not x[0]]
        for a in s:
            for b in ns:
                if next(isos(a[2],b[2],1),None): st['4.1 simple~non-simple, |T|=%d'%(len(bl(next(iter(A.fib[a[1]]))[0])))]+=1
    st['simple |T|>=3 tested']=sum(x[0] for g in lv.values() for x in g);st['non-simple tested']=sum(not x[0] for g in lv.values() for x in g)
    for i,b in enumerate(isos(p,p)):
        st['aut',{True:'lifts',False:'NO LIFT',None:'not simple-preserving'}[lifts(A,A,b)]]+=1
        if i>=3000: st['aut cap']=1;break
    return st
def relabel(A,secs,rng):
    n=A.n;real=[tuple(R) for R in A.real];t0=time.time();st=Counter();key=[len(l) for l in A.P.lev];seen=set()
    while time.time()-t0<secs:
        new=list(real)
        for _ in range(rng.choice((1,1,2))):
            k=rng.randrange(len(real));t=list(range(n))
            for _ in range(rng.randint(1,2)):
                i,j=rng.sample(range(n),2);t[i],t[j]=t[j],t[i]
            new[k]=tuple(sum(1<<t[i] for i in bl(c)) for c in new[k])
        fz=frozenset(map(frozenset,new))
        if fz in seen: continue
        seen.add(fz)
        s0=None;R0=new[0]                      # classes keep their entry of y
        srt=[sorted(R,key=lambda c:A.S[c0(c,R,r)]) if 0 else R for R,r in zip(new,real)]
        order=[sorted(range(len(r)),key=lambda j:A.S[r[j]]) for r in real]
        v,_=solve([[bl(R[j]) for j in o] for R,o in zip(new,order)],n,rng,3)
        if v is None: st['no values']+=1;continue
        yy=[sum(v[i] for i in bl(c)) for c in new[0]];r2,S2=all_real(v,yy);st['pairs']+=1
        if len(r2)>40: st['many realizations']+=1;continue
        B=E(v,yy,r2,S2)
        if not B.L: st['not L']+=1;continue
        st['L']+=1
        if len(B.fib)!=len(A.fib): continue
        B.interval()
        if [len(l) for l in B.P.lev]!=key: continue
        b=next(isos(A.P,B.P,1),None)
        if b is None: st['L, same size, not isomorphic']+=1;continue
        st['ISOMORPHIC, lift:%s, realizations %d/%d'%(lifts(A,B,b),len(A.real),len(B.real))]+=1
    return st
def load(files):
    out=[];seen=set()
    for f in files:
        for line in open(f):
            if line.startswith("CANDIDATE True"):
                v=eval(re.search(r"val (\[.*?\])",line)[1]);y=eval(re.search(r" y (\[.*?\])",line)[1])
                if tuple(sorted(v)) not in seen: seen.add(tuple(sorted(v)));out.append((v,y))
    return out
def main():
    ex=[([22,9,13,27,26,20,4,21,25,3],[44,58,68])]+load(["out/ctrex7.txt","out/ctrex7b.txt","out/ctrex8.txt"])
    k,K,secs=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);rng=random.Random(k)
    for i,(v,y) in enumerate(ex):
        if i%K!=k: continue
        t0=time.time();real,S=all_real(v,y);A=E(v,y,real,S);A.S=S
        assert A.L and any(S[g] in v for z in A.D for g in z)
        print(i,"n",A.n,"rank",A.n-len(y),"real",len(real),"interval",len(A.fib),dict(tests(A)),round(time.time()-t0),flush=True)
        if secs: print("   relabel",dict(relabel(A,secs,rng)),flush=True)
if __name__=="__main__":
    import threading
    sys.setrecursionlimit(100000);threading.stack_size(512<<20)
    th=threading.Thread(target=main);th.start();th.join()
