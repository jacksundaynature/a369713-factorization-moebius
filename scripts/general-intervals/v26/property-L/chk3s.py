"""Exact exclusion of every candidate of allpartner2: for each candidate enumerate all possible psi (letter bijections of the
classes, consistent on shared groups), transport every relation z~z' of the original, demand equal contents, add the relations
between the sums (all matchings), and ask whether the resulting space forces w=sigma(g), equal/zero values, or a fifth realization."""
import sys,itertools,ctrex
from partner import *
val=[22,9,13,27,26,20,4,21,25,3];y=[44,58,68]
O=[[(0,1,2),(4,6,8,9),(3,5,7)],[(5,7,9),(2,4,6,8),(0,1,3)],[(2,3,6),(1,7,8,9),(0,4,5)],[(2,3,6),(1,4,5,9),(0,7,8)]]
val=[22,9,13,27,26,20,4,21,25,3];y=[44,58,68]
mk=lambda t:sum(1<<i for i in t)
real,S=all_real(val,y);assert {frozenset(R) for R in real}=={frozenset(mk(c) for c in R) for R in O}
F0=[sorted(f) for f in fibres(val,real,S) if len(f)>1]
CL=[(k,j) for k in range(4) for j in range(3)]
Gs=sorted({h for R in O for c in R for h in subs(mk(c))})
where={h:[(k,j) for k,j in CL if h&~mk(O[k][j])==0] for h in Gs}
def psis(I):
    """I[k][j]: image classes (masks); yields dict M->masks"""
    psi={}
    def rec(i):
        if i==12: yield dict(psi);return
        k,j=CL[i];c=O[k][j]
        seen=set()
        for im in itertools.permutations(bl(I[k][j])):
            t=dict(zip(c,im));new={};ok=True
            for h in subs(mk(c)):
                x=sum(1<<t[a] for a in bl(h))
                if h in psi:
                    if psi[h]!=x: ok=False;break
                else: new[h]=x
            if not ok: continue
            key=tuple(sorted(new.items()))
            if key in seen: continue
            seen.add(key)
            if set(new.values())&set(psi.values()): continue
            psi.update(new);yield from rec(i+1)
            for h in new: del psi[h]
    yield from rec(0)
def vec(a,b): return [(a>>i&1)-(b>>i&1) for i in range(10)]
def forced_bad(piv,img):
    r=len(piv);R=lambda v:len(rref(list(piv.values())+[v],10))==r
    for h in img:
        for w in range(10):
            if R(vec(h,1<<w)): return 'forces w=sigma(g)'
    for i in range(10):
        for j in range(i):
            if R(vec(1<<i,1<<j)): return 'forces equal values'
    return None
def analyse(I):
    out=Counter()
    for psi in psis(I):
        why=None;todo=[];piv={}
        for f in F0:
            z0=[psi[h] for h in f[0]]
            for z in f[1:]:
                z1=[psi[h] for h in z]
                if sum(z0)!=sum(z1) : why='contents differ';break
                a=Counter(z0)-Counter(z1);b=Counter(z1)-Counter(z0);a=list(a.elements());b=list(b.elements())
                if len(a)!=len(b): why='numbers of groups differ';break
                todo.append((a,b))
            if why: break
        if why: out[why]+=1;continue
        def go(i,piv):
            if i==len(todo): return [forced_bad(piv,psi.values()) or 'SURVIVES']
            a,b=todo[i];res=[];opts=[]
            for p in itertools.permutations(b):
                q=rref(list(piv.values())+[vec(s,t) for s,t in zip(a,p)],10);opts.append(q)
            if any(len(q)==len(piv) for q in opts): return go(i+1,piv)
            for q in opts:
                b_=forced_bad(q,psi.values())
                res+= [b_] if b_ else go(i+1,q)
            return res
        todo.sort(key=lambda t:len(t[0]))
        r=set(go(0,{}));out['SURVIVES' if 'SURVIVES' in r else 'forced: '+'/'.join(sorted(r))]+=1
    return out
print("control (original):",dict(analyse([[mk(c) for c in R] for R in O])),flush=True)
seen=set();tot=Counter();n=0
# Candidates by block partitions only; matchings of the entries are free in go(). Use ALL compatible partitions (run out/allcompat).
for line in open(sys.argv[1]):
    m=tuple(map(int,line.split()));I=[m[i:i+3] for i in range(0,12,3)]
    if I in [list(x) for x in seen]: continue
    n+=1;tot+=analyse(I)
print("partitions",n,dict(tot))
