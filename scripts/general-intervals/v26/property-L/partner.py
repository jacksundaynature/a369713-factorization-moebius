"""For a counterexample to the identity lift: look for a sum-free pair joined to it by a local gluing that relabels one realization.
psi = tau on the groups inside classes of R_k0, identity on the others; tau must fix (as a set) every group shared with other realizations."""
import re,sys,random,time,itertools
from ctrex import *
def bl(c): return tuple(i for i in range(c.bit_length()) if c>>i&1)
def sf(val,real,S):
    W=set(val)
    for R in real:
        for c in R:
            if S[c] in W: return False
            s=(c-1)&c
            while s:
                if s&(s-1) and S[s] in W: return False
                s=(s-1)&c
    return True
def subs(c):
    s=c
    while s:
        if s&(s-1): yield s
        s=(s-1)&c
def fibres(val,real,S):
    f=defaultdict(set)
    for R in real:
        for combo in itertools.product(*[subfam(c) for c in R]):
            z=tuple(sorted(g for q in combo for g in q));C=0
            for g in z:C|=g
            f[tuple(sorted([v for i,v in enumerate(val) if not C>>i&1]+[S[g] for g in z]))].add(z)
    return {frozenset(v) for v in f.values()}
def run(val,y,secs,seed=0):
    rng=random.Random(seed);n=len(val);real,S=all_real(val,y);real=[tuple(sorted(R,key=lambda c:(S[c],c))) for R in real]
    print("n",n,"realizations",[[bl(c) for c in R] for R in real])
    G=[{h for c in R for h in subs(c)} for R in real];F0=None;t0=time.time();st=Counter()
    print("shared groups per realization",[len(G[i]&set().union(*[G[j] for j in range(len(G)) if j!=i])) for i in range(len(G))])
    print("violations",[(bl(h),val.index(S[h])) for g in G for h in g if S[h] in val])
    ap=lambda t,h:sum(1<<t[i] for i in bl(h))
    while time.time()-t0<secs:
        k=rng.randrange(len(real));oth=set().union(*[G[j] for j in range(len(G)) if j!=k]);sh=G[k]&oth
        t=list(range(n))
        for _ in range(rng.randint(1,3)):
            i,j=rng.sample(range(n),2);t[i],t[j]=t[j],t[i]
        if any(ap(t,h)!=h for h in sh): st['breaks shared']+=1;continue
        Rk=tuple(ap(t,c) for c in real[k])
        if {ap(t,h) for h in G[k]}&oth!=sh: st['new shared']+=1;continue
        R2=[real[j] if j!=k else Rk for j in range(len(real))]
        v2,dim=solve([[bl(c) for c in R] for R in R2],n,rng,3)
        if v2 is None: st['nosol']+=1;continue
        y2=[sum(v2[i] for i in bl(c)) for c in R2[0]];r2,S2=all_real(v2,y2)
        if {frozenset(R) for R in r2}!={frozenset(R) for R in R2}: st['other realizations']+=1;continue
        if not sf(v2,r2,S2): st['not sf']+=1;continue
        if F0 is None: F0=fibres(val,real,S)
        psi={h:h for g in G for h in g}
        for h in G[k]: psi[h]=ap(t,h)
        if {frozenset(tuple(sorted(psi[h] for h in z)) for z in f) for f in F0}!=fibres(v2,r2,S2): st['fibres differ']+=1;continue
        print("PARTNER tau",t,"on realization",k,"val",v2,"y",y2,dict(st));return True
    print("none",dict(st));return False
if __name__=="__main__":
    for line in open(sys.argv[1]):
        if line.startswith("CANDIDATE True"):
            val=eval(re.search(r"val (\[.*?\])",line)[1]);y=eval(re.search(r" y (\[.*?\])",line)[1])
            run(val,y,25);print(flush=True)
