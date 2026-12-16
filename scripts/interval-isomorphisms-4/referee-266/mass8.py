"""(iv) all xbar (non-unit blocks, disconnected allowed) with mass <= M:
   iso classes of [0,x]  vs  'N(x), N(y) joined by a Theorem I psi'.
   Also: one-pass N is idempotent; and (strong form) every iso between normal forms is
   Psi o alpha with alpha a product of automorphisms of the 9 small components."""
import sys, time, pickle
from collections import defaultdict, Counter
from lib266 import *
from lib266 import _mons_rg
M=int(sys.argv[1]); D=M  # colours
LIM=int(sys.argv[2]) if len(sys.argv)>2 else 400
t0=time.time()
# enumerate
res=set()
def rec(rem, maxdeg, used, cur):
    if cur: res.add(canon(cur))
    for dg in range(min(maxdeg, rem), 1, -1):
        for m, nu in _mons_rg(dg, used, D):
            rec(rem-dg, dg, nu, cur+[m])
rec(M, M, 0, [])
X=sorted(res)
print('objects (mass<=%d):'%M, len(X), '%.1fs'%(time.time()-t0), flush=True)
DD=2*M  # pad width (R2 adds mass)
P={}; key={}
for x in X:
    p=Poset(pad(x,DD)); P[x]=p; key[x]=wl(p)
buckets=defaultdict(list)
for x in X: buckets[key[x]].append(x)
# exact classes
classes=[]
for k,xs in buckets.items():
    cl=[]
    for x in xs:
        for c in cl:
            if isos(P[c[0]],P[x],want_all=False): c.append(x); break
        else: cl.append([x])
    classes+=cl
print('classes', len(classes), 'nontrivial', sum(1 for c in classes if len(c)>1), '%.1fs'%(time.time()-t0), flush=True)
cls={x:i for i,c in enumerate(classes) for x in c}
# normal forms
NF={}
nonidem=0
for x in X:
    n=normal_form(pad(x,DD)); NF[x]=n
    if normal_form(pad(x,DD),once=True)!=n: nonidem+=1; print('  one pass not enough:', showe(x))
print('N computed; one-pass N differs from iterated N for', nonidem, 'objects', flush=True)
# check: same class => psi between N; different class within same size => no psi (by size bucket)
viol=[]; npairs=0
for c in classes:
    # psi-relation is an equivalence (compose / invert), so a star from c[0] suffices
    reps=[]
    for x in c:
        cx=canon(NF[x])
        if cx not in reps: reps.append(cx)
    for j in range(1,len(reps)):
        npairs+=1
        a=pad(reps[0],DD); b=pad(reps[j],DD)
        if not psi_exists(a,b): viol.append((a,b))
print('same-class distinct-N pairs (star)', npairs, 'violations (no psi between N)', len(viol), [ (showe(a),showe(b)) for a,b in viol[:10]], '%.1fs'%(time.time()-t0), flush=True)
# converse within equal |down|: psi between N(x),N(y) but not isomorphic
bysize=defaultdict(list)
for i,c in enumerate(classes): bysize[P[c[0]].n].append(i)
conv=0; tested=0
for n,ids in bysize.items():
    for a in range(len(ids)):
        for b in range(a+1,len(ids)):
            x=classes[ids[a]][0]; y=classes[ids[b]][0]
            if Counter(deg(m) for m in Mset(NF[x]))!=Counter(deg(m) for m in Mset(NF[y])): continue
            tested+=1
            if psi_exists(NF[x],NF[y]): conv+=1; print('  converse violation', showe(x), showe(y))
print('converse: candidate non-iso pairs tested', tested, 'violations', conv, '%.1fs'%(time.time()-t0), flush=True)
pickle.dump((X,classes,{x:NF[x] for x in X}), open('mass%d.pkl'%M,'wb'))
