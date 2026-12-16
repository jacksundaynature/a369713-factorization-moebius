import sys,time
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import factorial
# monomial = sorted tuple of colour letters; element = sorted tuple of monomials of degree>=2
def splits(B):
    out=set();n=len(B)
    for m in range(1,2**n-1):
        a=tuple(B[i] for i in range(n) if m>>i&1);b=tuple(B[i] for i in range(n) if not m>>i&1);out.add(tuple(sorted((a,b))))
    return out
norm=lambda bl:tuple(sorted(b for b in bl if len(b)>=2))
@lru_cache(None)
def down(y):
    S={y}
    for i,B in enumerate(y):
        if i and y[i-1]==B: continue
        for a,b in splits(B): S|=down(norm(y[:i]+y[i+1:]+(a,b)))
    return frozenset(S)
rk=lambda y:sum(len(b)-1 for b in y)
def mat(y):
    E=sorted(down(y),key=lambda z:(rk(z),z)); ix={e:i for i,e in enumerate(E)}
    D=[set(ix[d] for d in down(e)) for e in E]; n=len(E)
    U=[set() for _ in E]
    for i in range(n):
        for j in D[i]: U[j].add(i)
    return E,D,U
def refine(D,U,c):
    while 1:
        s=[(c[i],tuple(sorted(Counter(c[j] for j in D[i]).items())),tuple(sorted(Counter(c[j] for j in U[i]).items()))) for i in range(len(D))]
        ids={v:k for k,v in enumerate(sorted(set(s)))}; d=[ids[v] for v in s]
        if len(ids)==len(set(c)): return d
        c=d
def exists(P,c1,Q,c2):
    a=refine(P[1],P[2],c1);b=refine(Q[1],Q[2],c2)
    # compare jointly: signatures via sorted histogram
    if sorted(Counter(a).items())!=sorted(Counter(b).items()): return False
    cnt=Counter(a); amb=[v for v in cnt if cnt[v]>1]
    if not amb:
        ia={v:i for i,v in enumerate(a)};f=[0]*len(a);ib={v:i for i,v in enumerate(b)}
        for v in ia: f[ia[v]]=ib[v]
        return all({f[j] for j in P[1][i]}==Q[1][f[i]] for i in range(len(a)))
    v=min(amb,key=lambda v:(cnt[v],v)); i=a.index(v); m=max(a)+1
    for j in range(len(b)):
        if b[j]==v and exists(P,a[:i]+[m]+a[i+1:],Q,b[:j]+[m]+b[j+1:]): return True
    return False
def autsize(P,c=None):
    c=refine(P[1],P[2],c or [0]*len(P[0])); cnt=Counter(c); amb=[v for v in cnt if cnt[v]>1]
    if not amb: return 1
    v=min(amb); i=c.index(v); m=max(c)+1; c1=c[:i]+[m]+c[i+1:]
    o=sum(1 for j in range(len(c)) if c[j]==v and exists(P,c1,P,c[:j]+[m]+c[j+1:]))
    return o*autsize(P,c1)
def ker(P):
    n=0;c=[]
    for e in P[0]:
        if rk(e)==1: n+=1;c.append(n)
        else: c.append(0)
    return autsize(P,c)
def inter(a,b): return sum((Counter(a)&Counter(b)).values())
K9=dict(zip(['u5','u3,u2','u3,u3','u4,u2','u2v,u2','u2v,uv','u2v,uv2','u2v,u2w','u2v,u2v'],
 [('uuuuu',),('uuu','uu'),('uuu','uuu'),('uuuu','uu'),('uuv','uu'),('uuv','uv'),('uuv','uvv'),('uuv','uuw'),('uuv','uuv')]))
for k,v in K9.items():
    P=mat(norm(tuple(map(tuple,v)))); print(k,len(P[0]),'A',autsize(P),'C',ker(P))

def canon(y):
    cs=sorted({c for B in y for c in B})
    if not cs: return ()
    # colour invariants to cut permutations
    prof={c:tuple(sorted((len(B),B.count(c)) for B in y if c in B)) for c in cs}
    groups={}
    for c in cs: groups.setdefault(prof[c],[]).append(c)
    from itertools import product
    best=None; ks=sorted(groups)
    for ps in product(*[permutations(groups[k]) for k in ks]):
        m={c:i for i,c in enumerate(c for p in ps for c in p)}
        t=tuple(sorted(tuple(sorted(m[c] for c in B)) for B in y))
        if best is None or t<best: best=t
    return best
def ips(n,mx):
    if n==0: yield (); return
    for a in range(min(n,mx),1,-1):
        for r in ips(n-a,a): yield (a,)+r
def rgs(sizes):
    out={()}
    for s in sizes:
        new=set()
        for y in out:
            m=1+max([c for B in y for c in B],default=-1)
            def rec(cur,lo,mm):
                if len(cur)==s: new.add(tuple(sorted(y+(tuple(cur),)))); return
                for c in range(lo,mm+1): rec(cur+[c],c,max(mm,c+1))
            rec([],0,m)
        out={canon(y) for y in new}
    return out
def N(y):
    y=list(y); r=[]
    for i,B in enumerate(y):
        c=Counter(B); u=max(c,key=lambda q:c[q]); k=c[u]
        if k in(3,4) and len(B)-k<=1 and all(C.count(u)<=1 for j,C in enumerate(y) if j!=i):
            R=list(B); R.remove(u); r+= [(u,u),tuple(R)]
        else: r.append(B)
    s=[]
    for i,B in enumerate(r):
        c=Counter(B); u=max(c,key=lambda q:c[q])
        if len(B)==3 and c[u]==2 and all(inter(B,C)<=1 for j,C in enumerate(r) if j!=i):
            v=[q for q in B if q!=u][0]; s+=[(u,u),tuple(sorted((u,v)))]
        else: s.append(B)
    return tuple(sorted(s))
def comps(y):
    y=list(y); seen=set(); out=[]
    for i in range(len(y)):
        if i in seen: continue
        st=[i];c=[]; seen.add(i)
        while st:
            a=st.pop(); c.append(y[a])
            for b in range(len(y)):
                if b not in seen and inter(y[a],y[b])>=2: seen.add(b); st.append(b)
        out.append(canon(tuple(c)))
    return out
nine={canon(tuple(map(tuple,v))):(4 if k=='u5' else 2) for k,v in K9.items()}
memo={}
def data(K):
    if K not in memo: P=mat(K); memo[K]=(P,autsize(P))
    return memo[K]
def isom(K,L):
    if K==L: return True
    P,Q=data(K)[0],data(L)[0]
    return len(P[0])==len(Q[0]) and exists(P,[0]*len(P[0]),Q,[0]*len(Q[0]))
t0=time.time(); tot=bad=badk=0
for m in range(2,int(sys.argv[1])+1):
    L=set()
    for s in ips(m,m): L|=rgs(s)
    for y in sorted(L):
        tot+=1; P=mat(y); cs=comps(N(y)); cl=[]; kk=1
        for K in cs:
            kk*=nine.get(K,1)
            for c in cl:
                if isom(K,c[0]): c[1]+=1; break
            else: cl.append([K,1])
        f=1
        for K,n in cl: f*=factorial(n)*data(K)[1]**n
        # for components not among the nine the kernel must be trivial
        if autsize(P)!=f: bad+=1; print('AUT',y,autsize(P),f)
        if ker(P)!=kk: badk+=1; print('KER',y,ker(P),kk)
    print('mass<=',m,'cases',tot,'bad',bad,badk,round(time.time()-t0),'s',flush=True)
