"""Intervals of higher rank with an m-mixed fibre. For each type the signature identity {K_d}+F ~ {K_d'}+G is solved with pairs/triples of random
values: W = core + union of a residual realization containing G and one filler; the interval is kept if it is reduced, sum-free and t is
unprotected (tested from U1-U3 on all realizations). Then mixswap.run checks every fibre. usage: mixsyn.py seed seconds"""
import sys,random,time,itertools
from collections import Counter
import mixswap as M
T=M.T;random.seed(int(sys.argv[1]));lim=float(sys.argv[2]);t0=time.time();n=Counter();good=Counter();tried=0;ranks=Counter()
c,x,e=1000,900,1100
def family(k,pool): return None
def unprot(W,y):
    if len(W)-len(y)>9: return False
    R=M.reals(W,y);vals=set(W)
    if len(R)>60: return False
    ms=set()
    for r in R:
        for g in r: ms|={s for s in M.subs(g) if len(s)>=2}
    if any(sum(s) in vals for s in ms) or set(W)&set(y): return False      # sum-free, reduced
    if any(Counter(s)[c]>=2 and Counter(s)[x] and Counter(s)[e] for s in ms): return False   # U1
    xe,cc,ccc,cxe=T((x,e)),(c,c),(c,c,c),T((c,x,e));sub=lambda a,g: not Counter(a)-Counter(g)
    for r in R:
        for a,b in((ccc,xe),(cc,cxe)):
            for i,g in enumerate(r):
                for j,h in enumerate(r):
                    if i!=j and sub(a,g) and sub(b,h) and (g!=a or h!=b): return False       # U2
    W0=M.minus(W,(c,c,c,x,e))
    for r in M.reals(W0,M.minus(y,(2*c,3*c))):
        for g in r:
            if any(len(s)==2 and sum(s)==2*c and s!=cc for s in M.subs(g)): return False      # U3
    return True
K=M.core(c,x,e);types=[('m','k'),('m','n'),('m','h'),('m','kn'),('km','n'),('km','h'),('km','v')]
def solve(d,d2):
    A=Counter(sum(K[d],()));B=Counter(sum(K[d2],()))
    # C(F)+A = C(G)+B: common extra content U; F uses U+(B-A), G uses U+(A-B)
    U=[random.choice([c,x,e]) if random.random()<.45 else random.randrange(1210,9000,10) for _ in range(random.randint(1,4))]
    cf=U+list((B-A).elements());cg=U+list((A-B).elements());sf=Counter(sum(g) for g in K[d2]);sf.subtract(sum(g) for g in K[d])
    # set partitions of cf and cg with S(F)+S(K_d)=S(G)+S(K_d'); adjust one free value by solving a linear condition is avoided: values are chosen by gluing
    def parts(L,mx):
        if not L: yield []; return
        for r in range(1,min(len(L),4)):
            for s in itertools.combinations(range(1,len(L)),r):
                g=[L[0]]+[L[i] for i in s];rest=[L[i] for i in range(1,len(L)) if i not in s]
                for q in parts(rest,mx): yield [g]+q
        # choose shapes symbolically: free values are variables; solve by trying to set one or two variables
    var=[i for i,v in enumerate(U) if v>1200]
    if not var: return None
    PF=list(parts(list(range(len(cf))),4));PG=list(parts(list(range(len(cg))),4))
    if not PF or not PG: return None
    ok=False
    for _ in range(30):
        pf,pg=random.choice(PF),random.choice(PG)
        if len(pf)+len(K[d])!=len(pg)+len(K[d2]): continue
        lhs=[('F',g) for g in pf]+[('k',sum(g)) for g in K[d]];rhs=[('G',g) for g in pg]+[('k',sum(g)) for g in K[d2]]
        random.shuffle(rhs);val=list(U)
        ff=lambda g,cc_,V:(sum((V[i] if i<len(U) else cc_[i]) for i in g))
        for it in range(6):
            bad=None
            for l,r in zip(lhs,rhs):
                a=l[1] if l[0]=='k' else ff(l[1],cf,val);b=r[1] if r[0]=='k' else ff(r[1],cg,val)
                if a!=b: bad=(l,r,a,b);break
            if not bad: ok=True;break
            l,r,a,b=bad;gl=[i for i in(l[1] if l[0]!='k' else[]) if i in var];gr=[i for i in(r[1] if r[0]!='k' else[]) if i in var]
            o=[(i,b-a) for i in gl if i not in gr]+[(i,a-b) for i in gr if i not in gl]
            if not o: break
            i,dl=random.choice(o);val[i]+=dl
            if val[i]<=0: break
        if ok: break
    if not ok: return None
    F=[T(val[i] if i<len(U) else cf[i] for i in g) for g in pf];G=[T(val[i] if i<len(U) else cg[i] for i in g) for g in pg]
    return F,G
pool={ty:[] for ty in types};kept=[]
while time.time()-t0<lim:
    ty=random.choice(types);d,d2=ty;tried+=1
    s=solve(d,d2)
    if s and all(v!=2*c and v!=3*c for g in s[0]+s[1] for v in g) and all(len(g)>1 for g in s[0]+s[1]) and not any(T(g)==T((x,e)) or Counter(g)[c]>2 for g in s[0]+s[1]): pool[ty].append(s)
    if len(pool[ty])<2: continue
    F,G=pool[ty][-1] if s else random.choice(pool[ty]);J,H=random.choice(pool[ty])
    W0=T(sum(F,())+sum(H,()))
    assert W0==T(sum(G,())+sum(J,()));S=Counter(sum(g) for g in F+H);assert S==Counter(sum(g) for g in G+J)
    W=T((c,c,c,x,e)+W0);y=T([2*c,3*c]+list(S.elements()))
    if len(W)>17 or not unprot(W,y): continue
    n['candidates']+=1
    if M.run(W,y,c,x,e,n): good[d+'-'+d2]+=1;ranks[len(W)-len(y)]+=1;kept.append((len(W)-len(y),d+'-'+d2,W,y))
print('seed',sys.argv[1],'tried',tried,'pools',{k:len(v) for k,v in pool.items()},'kept',dict(good),'ranks',dict(ranks));print(sorted(n.items(),key=str))
seen=set()
for k in sorted(kept):
    if k[1] not in seen: seen.add(k[1]);print('  smallest',k)
