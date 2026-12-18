"""Exhaustive: reduced sum-free pairs of rank R, values 1..V, block counts NS.
Interval classes; for every pair with non-injective evaluation: number of diagram automorphisms over
the identity (Theorem 5: must be 1); for up to CAP such pairs per class: |Aut P|, image of Aut Q, index,
and Theorem 10 test (lift <=> Delta-marks preserved) for every automorphism."""
import sys, time; sys.path.insert(0,'.')
from lifts import *
R=int(sys.argv[1]); V=int(sys.argv[2]); NS=[int(a) for a in sys.argv[3].split(',')]; CAP=int(sys.argv[4])
t0=time.time()
pairs=enumerate_pairs(R,V,NS)
print('pairs',len(pairs),f't={time.time()-t0:.1f}',flush=True)
for p in pairs:
    p.build(order=False)
    p.vi = len(p.D)==len(p.I)
    if not p.vi: p.build_order()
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
overid_tested=0; overid_bad=0; mixed=0; idx_hist=Counter(); thm10_auts=0; thm10_bad=0; idx_incons=0; autos_total=0; lifts_total=0
for cid,cl in enumerate(classes):
    nvi=[p for p in cl if not p.vi]
    if nvi and len(nvi)<len(cl): mixed+=1
    for p in nvi:
        overid_tested+=1
        if over_identity_count(p)!=1: overid_bad+=1; print('  THM5 FAIL',p.W,p.y)
    if not nvi:
        idx_hist[1]+=1; continue
    idxs=set()
    for p in nvi[:CAP]:
        AP,AQ,img=lift_data(p); imgs=set(img)
        assert len(imgs)==len(AQ)
        idxs.add(len(AP)//len(imgs)); autos_total+=len(AP); lifts_total+=len(imgs)
        mk=marks(p)
        for b in AP:
            l=tuple(b) in imgs
            pr=all(b[z] in mk and mk[b[z]]==b[d] for z,d in mk.items())
            thm10_auts+=1
            if l!=pr: thm10_bad+=1
    if len(idxs)>1: idx_incons+=1; print('  index differs in class',cid,idxs)
    i=max(idxs); idx_hist[i]+=1
    if i>1:
        p=nvi[0]; fib=Counter(p.pi)
        print(f'  class {cid}: index {i} members {len(cl)} (non-VI {len(nvi)}) rep W={p.W} y={p.y} ranks {p.ranknums()} |D|={len(p.D)} rho={fib[p.I.index(p.y)]} |W| over class {sorted(set(len(q.W) for q in cl))}',flush=True)
print('classes with non-VI and VI members:',mixed)
print('Theorem 5: over-identity automorphism count computed for',overid_tested,'non-VI pairs; count !=1:',overid_bad)
print('index histogram (classes):',dict(sorted(idx_hist.items())),'; classes with inconsistent index among tested members:',idx_incons)
print('automorphisms tested (with multiplicity over members):',autos_total,'lifting:',lifts_total)
print('Theorem 10 test: automorphisms',thm10_auts,'lift<>marks disagreements',thm10_bad)
print(f'done t={time.time()-t0:.1f}')
