"""Rank 5: Corollary 3 (every interval isomorphism preserves proper fibre sizes) and Corollary 11
(proper lift exists <=> Delta-marks preserved), exhaustive for values 1..V, blocks 6..10."""
import sys, time; sys.path.insert(0,'.')
from lifts import *
V=int(sys.argv[1]); ACAP=int(sys.argv[2])
t0=time.time()
pairs=enumerate_pairs(5,V,[6,7,8,9,10])
print('pairs',len(pairs),f't={time.time()-t0:.1f}',flush=True)
for p in pairs:
    p.build(order=False)
    fib=Counter(p.pi); top=p.I.index(p.y)
    p.fs=[fib[z] for z in range(len(p.I))]; p.top=top
    p.propmulti=any(m>1 for z,m in enumerate(p.fs) if z!=top)
    p.vi=len(p.D)==len(p.I)
    p.ig=p.interval_graph(); p.iinv=invariant(p.ig)
    if p.vi: p.D=[None]*len(p.D)
print('built',f't={time.time()-t0:.1f}',flush=True)
buckets=defaultdict(list); classes=[]
for p in pairs:
    f=None
    for cid in buckets[p.iinv]:
        if iso(classes[cid][0].ig,p.ig) is not None: f=cid;break
    if f is None: f=len(classes);classes.append([]);buckets[p.iinv].append(f)
    classes[f].append(p)
print('interval classes',len(classes),f't={time.time()-t0:.1f}',flush=True)
triv=0; checked=0; isos=0; bad=0; capped=0; autcount=0; rho_bad=0; dmr_bad=0
c11_auts=0; c11_bad=0; c11_classes=0; topobs=0; c11_capped=0
for cid,cl in enumerate(classes):
    if len(set(q.fs[q.top] for q in cl))>1: rho_bad+=1
    if len(set(len(q.D)-q.fs[q.top] for q in cl))>1: dmr_bad+=1
    if not any(q.propmulti for q in cl):
        triv+=1; continue
    checked+=1
    rep=cl[0]
    A=all_isos(rep.ig,rep.ig,cap=ACAP)
    if len(A)>=ACAP: capped+=1
    autcount+=len(A)
    for b in A:
        if any(rep.fs[b[z]]!=rep.fs[z] for z in range(len(rep.I)) if z!=rep.top): bad+=1
    for q in cl[1:]:
        m=iso(rep.ig,q.ig); isos+=1
        assert m is not None
        if any(q.fs[m[z]]!=rep.fs[z] for z in range(len(rep.I)) if z!=rep.top): bad+=1; print('  COR3 FAIL',rep.W,rep.y,q.W,q.y)
    # Corollary 11 on the representative (needs order)
    if rep.vi: continue
    c11_classes+=1
    rep.build_order()
    nD=len(rep.D); nI=len(rep.I)
    real=set(i for i in range(nD) if rep.pi[i]==rep.top)
    keepD=[i for i in range(nD) if i not in real]; keepI=[z for z in range(nI) if z!=rep.top]
    posD={v:k for k,v in enumerate(keepD)}; posI={v:k+len(keepD) for k,v in enumerate(keepI)}
    E=[(posD[a],posD[b]) for a,b in rep.Dcov if a in posD and b in posD]
    E+=[(posI[a],posI[b]) for a,b in rep.Icov if a in posI and b in posI]
    E+=[(posD[i],posI[rep.pi[i]]) for i in keepD]
    Gm=Graph(len(keepD)+len(keepI),[0]*len(keepD)+[1]*len(keepI),E)
    AQm=all_isos(Gm,Gm,cap=ACAP)
    if len(AQm)>=ACAP: c11_capped+=1
    img=set(tuple(m[posI[z]]-len(keepD) for z in keepI) for m in AQm)
    AQ=all_isos(rep.diagram_graph(),rep.diagram_graph(),cap=ACAP)
    full=set(tuple(m[nD+i]-nD for i in range(nI)) for m in AQ)
    mk=marks(rep)
    for b in A:
        bm=tuple(keepI.index(b[z]) for z in keepI)
        proper=bm in img
        pr=all(b[z] in mk and mk[b[z]]==b[d] for z,d in mk.items())
        c11_auts+=1
        if proper!=pr: c11_bad+=1
        if proper and tuple(b) not in full: topobs+=1
print('classes where every member has only singleton proper fibres (trivial):',triv)
print('classes checked:',checked,'; Aut(rep) automorphisms checked',autcount,'(classes hitting cap',capped,'); member isos',isos,'; fibre-size violations',bad)
print('classes with differing rho:',rho_bad,'; with differing |D|-rho:',dmr_bad)
print('Corollary 11 on reps of',c11_classes,'non-VI classes with a proper multiple fibre somewhere: automorphisms',c11_auts,'proper-lift<>marks disagreements',c11_bad,'; caps hit',c11_capped)
print('automorphisms with a proper lift but no full lift (top obstruction):',topobs)
print(f'done t={time.time()-t0:.1f}')
