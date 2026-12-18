import sys; sys.path.insert(0, '.')
from qd import *
from collections import Counter
ex = {
 'E': ([1,1,3,3,5],[6,7]),
 'F': ([3,4,5,6,7,8],[9,11,13]),
 'S23': ([1,2,3,3,3,4,4,4],[5,6,13]),
 'P38': ([1,3,3,3,5],[6,9]),
 'A9': ([1,1,3,3,4,7,7,9,9],[6,10,10,18]),
 'A10': ([1,3,3,5,7,7,9,9,13,13],[6,14,16,16,18]),
 'B9a': ([1,1,3,3,4,7,8,8,10],[6,11,11,17]),
 'B9b': ([2,3,4,4,6,6,6,7,7],[8,9,10,18]),
 'B10': ([1,3,3,5,5,7,7,9,9,11],[6,8,14,14,18]),
 'C9': ([1,2,3,3,5,7,7,8,8],[6,9,10,19]),
 'C10': ([1,3,3,5,5,7,7,9,9,11],[6,8,12,16,18]),
}
P = {}
for k,(W,y) in ex.items():
    p = Pair(W,y).build(); P[k]=p
    fib = Counter(p.pi)
    multi = {p.I[z]: m for z,m in fib.items() if m>1}
    print(k, 'reals', len(p.reals), [R for R in p.reals], 'sumfree', p.sumfree(), 'reduced', p.reduced())
    print('   |M|', len(p.M), '|D|', len(p.D), '|I|', len(p.I), 'ranks', p.ranknums(), 'branch sizes', [len(b) for b in p.branch],
          'multi fibers', multi, 'isolated', isolated(p), 'sigs', [elementary_sig(R) for R in p.reals])
# E vs F
print('E~F interval iso:', iso(P['E'].interval_graph(), P['F'].interval_graph()) is not None)
# branch intersections of E
b = P['E'].branch; print('E branch intersection', sorted(b[0] & b[1]))
# 2.3 representatives of {4,5,6,9}
p = P['S23']; z = p.I.index((4,5,6,9)); print('S23 reps of (4,5,6,9):', [p.D[i] for i in range(len(p.D)) if p.pi[i]==z])
# 3.8 atoms and coatoms
p = P['P38']
r = p.ranknums(); print('P38 ranks', r)
Ii = {Z:i for i,Z in enumerate(p.I)}
lc = {}
for a,bb in p.Icov: lc.setdefault(bb,[]).append(p.I[a])
for Z in p.I:
    if len(p.W)-len(Z)==2: print('  coatom', Z, 'lower covers', lc[Ii[Z]])
# automorphisms of interval and of diagram: count
def count_autos(G):
    # count via enumeration of all isos: simple backtracking count
    cnt=[0]
    c1,c2 = joint_refine(G, list(G.cols), G, list(G.cols))
    def rec(c1,c2,d):
        C=Counter(c1)
        if all(v==1 for v in C.values()):
            pos={c:i for i,c in enumerate(c2)}; m=[pos[c] for c in c1]
            if all((m[a],m[b]) in G.E for a,b in G.E): cnt[0]+=1
            return
        t=min((k for k,v in C.items() if v>1), key=lambda k:(C[k],k))
        v=next(i for i in range(G.n) if c1[i]==t); nc=hash(('ind',d,t))
        for w in range(G.n):
            if c2[w]!=t: continue
            e1=list(c1); e2=list(c2); e1[v]=nc; e2[w]=nc
            f1,f2=joint_refine(G,e1,G,e2)
            if f1 is not None: rec(f1,f2,d+1)
    rec(c1,c2,0); return cnt[0]
print('P38 |Aut interval|', count_autos(p.interval_graph()), '|Aut Q|', count_autos(p.diagram_graph()))
# specific automorphism swapping A=<1,3>, B=<1,5> and coatoms {4,5,6}? check it exists and does not lift
names = {'A':(3,3,4,5),'B':(3,3,6),'C':(1,5,6,3) ,'D':(1,3,3,8)}
# the classes of the seven: pairwise
for grp in [['A9','A10'],['B9a','B9b','B10'],['C9','C10']]:
    for i in range(1,len(grp)):
        a,bq=P[grp[0]],P[grp[i]]
        print(grp[0],grp[i],'interval iso',iso(a.interval_graph(),bq.interval_graph()) is not None,'Q iso',iso(a.diagram_graph(),bq.diagram_graph()) is not None)
print('A9 vs B9a interval iso', iso(P['A9'].interval_graph(),P['B9a'].interval_graph()) is not None)
