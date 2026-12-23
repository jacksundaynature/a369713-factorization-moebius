"""completeness test: for every reduced non-sum-free pair with L, values 1..10, rank<=4, blocks<=7, and every violation (g,w), the space
F+<w-g> (F = fibre span computed from the values) must be among the accepted states of the search for its own R0."""
from rank4L import *
import rank4L,pairs,sys
from lift import analyse
k,K=int(sys.argv[1]),int(sys.argv[2]);cache={};st=Counter()
def accepted(W,R0,g):
    key=(W,T(R0),g)
    if key in cache: return cache[key]
    C=Case(W,R0);acc=set();orig=Case.examine
    def ex(s,V,u=True):
        e=orig(s,V,u)
        if e is not None: acc.add(V.key())
        return e
    Case.examine=ex
    try: search(W,R0,0,g)
    finally: Case.examine=orig
    cache[key]=acc;return acc
i=-1
for n in range(4,8):
    for W in itertools.combinations_with_replacement(range(1,11),n):
        i+=1
        if i%K!=k: continue
        for y,Rs in pairs.realizations_by_y(W).items():
            if not 2<=n-len(y)<=4 or not any(v%2==0 and v//2 in W for v in y): continue
            if any(len(c)==1 for R in Rs for c in R): continue
            M=pairs.groups(Rs);viol=[(g,sum(g)) for g in M if sum(g) in W]
            if not viol or not pairs.reduced(y,Rs) or not analyse(W,Rs)[0]: continue
            for g,w in viol:
                R0=next(R for R in Rs if T(g+(w,)) in R);rest=list(R0);rest.remove(T(g+(w,)))
                nm={w:0}
                for a in g+tuple(a for c in rest for a in c): nm.setdefault(a,len(nm))
                f=lambda c:T(nm[a] for a in c);W1=f(W);g1=f(g);R1=[T((0,)+g1)]+sorted(f(c) for c in rest)
                C=Case(W1,R1);x=[0]*C.d
                for a,b in nm.items(): x[b]=a
                rel=C.fibres([T(f(c) for c in R) for R in Rs],lambda h:sum(x[a] for a in h))
                V=Sp(C.d).plus(rel+[C.vec((0,),g1)])
                st['pairs*violations']+=1;st['found' if V.key() in accepted(W1,R1,g1) else 'MISSING']+=1
                if V.key() not in accepted(W1,R1,g1) and st['MISSING']<4: print("MISSING",W,y,g,w,Rs)
print(k,dict(st),"cases",len(cache),flush=True)
