"""moves.md, Theorem 38.10 (order part): random systems of families without numbers.  testY.py seed seconds
A system is a list of multisets of groups ("realizations").  G=xxxxy lies in some of them.  Target: G -> {xx,xxxy}, all else unchanged (psi=id).
Checks that Phi (local map Phi_0 on members of type G, identity elsewhere) is well defined, a bijection of the unions of the lower sets, and an order isomorphism."""
import sys,random,time
from collections import Counter
from itertools import combinations
random.seed(int(sys.argv[1]));L=float(sys.argv[2]);t0=time.time()
T=lambda c:tuple(sorted(c))
def parts(s):
    s=list(s)
    if not s: yield ();return
    a,r=s[0],s[1:]
    for k in range(len(r)+1):
        for I in combinations(range(len(r)),k):
            for p in parts([r[i] for i in range(len(r)) if i not in I]): yield (T([a]+[r[i] for i in I]),)+p
memo={}
def low1(g):
    if g not in memo: memo[g]={T(b for b in p if len(b)>1) for p in parts(g)}
    return memo[g]
def low(R):
    o={()}
    for g in R: o={T(a+b) for a in o for b in low1(g)}
    return o
def le(k,l):
    # k packs into l
    k=sorted(k,key=len,reverse=True)
    def go(i,rem):
        if i==len(k): return True
        c=Counter(k[i]);seen=set()
        for j,r in enumerate(rem):
            if T(r.elements()) in seen: continue
            seen.add(T(r.elements()))
            if all(r[a]>=n for a,n in c.items()):
                q=list(rem);q[j]=r-c
                if go(i+1,q): return True
        return False
    return go(0,[Counter(g) for g in l])
G=T('xxxxy');f=lambda *s:T(T(c) for c in s)
P0={f():f(),f('xx'):f('xx'),f('xxx'):f('xx','xx'),f('xxy'):f('xxy'),f('xx','xx'):f('xxx'),f('xx','xxy'):f('xxxy'),f('xxxy'):f('xx','xxy'),f('xxxx'):f('xx','xxx'),f('xxxxy'):f('xx','xxxy')}
isG=lambda g:g.count('x')>=2 and set(g)<=set('xy') and g.count('y')<=1
def Phi(k):
    a=T(g for g in k if isG(g))
    return None if a not in P0 else T(P0[a]+tuple(g for g in k if not isG(g)))
def cond(Rs):
    for R in Rs:
        o=list(R)
        if G in o:
            o.remove(G)
            if any(g.count('x')>1 for g in o): return 'L1'
        else:
            if any(g.count('x')>2 for g in o): return 'L2a'
            if sum(g.count('x')==2 for g in o)>1: return 'L2b'
    return 'ok'
st=Counter()
def rnd(): return T(random.choice('xxxyyabc') for _ in range(random.randint(2,4)))
while time.time()-t0<L:
    Rs=[]
    for i in range(random.randint(2,3)):
        R=[rnd() for _ in range(random.randint(1,2))]
        if i==0 or random.random()<.3: R.append(G)
        Rs.append(T(R))
    c=cond(Rs)
    if c=='ok' and len(set(G in R for R in Rs))<2 and random.random()<.9: continue
    if c!='ok' and st[c]>300: continue
    new=[T(tuple(g for g in R if g!=G)+f('xx','xxxy')*(G in R)) for R in Rs]
    D=set().union(*map(low,Rs));E=set().union(*map(low,new))
    if len(D)>350: continue
    F={k:Phi(k) for k in D};ok=None not in F.values() and len(set(F.values()))==len(D) and set(F.values())==E
    if ok:
        q=list(D)
        if len(q)>70: 
            pr=[(random.choice(q),random.choice(q)) for _ in range(1500)]+[(a,b) for a in random.sample(q,20) for b in q]
        else: pr=[(a,b) for a in q for b in q]
        ok=all(le(a,b)==le(F[a],F[b]) for a,b in pr)
    st[c]+=1;st[c,'mixed' if len(set(G in R for R in Rs))>1 else 'same','iso' if ok else 'NOT iso']+=1
    if c=='ok' and not ok: print('FAIL',Rs);break
    if c=='ok' and any(g.count('x')==2 for R in Rs if G not in R for g in R): st['ok with xx outside G']+=1
for k in sorted(st,key=str): print(k,st[k])
