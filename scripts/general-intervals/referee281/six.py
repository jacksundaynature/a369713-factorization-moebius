import sys, time; sys.path.insert(0,'.')
from lifts import *
ex = {
 'Delta': ([1,3,3,3,5],[6,9]),
 'C1': ([1,1,1,3,3,3,5],[2,6,9]),
 'C2': ([1,2,5,5,5,8,12],[10,13,15]),
 'C3': ([1,1,3,3,3,5,7],[6,8,9]),
 'C4': ([1,1,3,3,3,3,5],[4,6,9]),
 'C5': ([1,3,3,3,3,3,5],[6,6,9]),
 'E': ([1,1,3,3,5],[6,7]),
 'V': ([1,1,10,10,100],[11,111]),
 'prodDelta': ([1,3,3,3,5,20,20],[6,9,40]),
}
t0=time.time()
for k,(W,y) in ex.items():
    p = Pair(W,y).build()
    fib = Counter(p.pi)
    AP, AQ, img = lift_data(p)
    mk = marks(p)
    # Theorem 10 test: lift <=> marks preserved
    imgs = set(img)
    agree = 0; disagree = 0
    for b in AP:
        lifts = tuple(b) in imgs
        pres = all(b[z] in mk and mk[b[z]] == b[d] for z, d in mk.items())
        if lifts == pres: agree += 1
        else: disagree += 1
    print(k, 'reals', len(p.reals), p.reals, 'sumfree', p.sumfree(), 'reduced', p.reduced(), '|W|', len(p.W))
    print('   ranks', p.ranknums(), '|D|', len(p.D), '|P|', len(p.I), 'rho', fib[p.I.index(p.y)],
          'nontrivial fibres', sorted((p.I[z], m) for z, m in fib.items() if m > 1),
          '|Aut P|', len(AP), '|Aut Q|', len(AQ), 'image', len(imgs), 'index', len(AP)//len(imgs),
          'over-id', over_identity_count(p), 'Delta-marks', len(mk), 'Thm10 agree/disagree', agree, disagree, f't={time.time()-t0:.1f}')
# Mobius / coatom lower cover counts for Delta and V
for k in ['Delta','V']:
    p = Pair(*ex[k]).build(); lc=Counter(b for a,b in p.Icov)
    co=[i for i,Z in enumerate(p.I) if len(p.W)-len(Z)==2]
    print(k,'coatom lower-cover counts', sorted(lc[i] for i in co), 'atoms', sum(1 for Z in p.I if len(p.W)-len(Z)==1))
