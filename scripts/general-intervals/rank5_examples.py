# coordinator's check of Theorem 9.33 and Proposition 9.34, from the definitions (own poset and isomorphism code)
import sys, os, itertools
from collections import Counter
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'rank4_census.py')).read().split("lo,hi=int")[0])
E={'A9':((1,1,3,3,4,7,7,9,9),(6,10,10,18)),'A10':((1,3,3,5,7,7,9,9,13,13),(6,14,16,16,18)),
   'B9a':((1,1,3,3,4,7,8,8,10),(6,11,11,17)),'B9b':((2,3,4,4,6,6,6,7,7),(8,9,10,18)),'B10':((1,3,3,5,5,7,7,9,9,11),(6,8,14,14,18)),
   'C9':((1,2,3,3,5,7,7,8,8),(6,9,10,19)),'C10':((1,3,3,5,5,7,7,9,9,11),(6,8,12,16,18))}
P={}
for k,(W,y) in E.items():
    R=reals(W,y); M=set(g for r in R for c in r for m in range(2,len(c)+1) for g in itertools.combinations(c,m))
    sf=all(sum(g) not in W for g in M); red=all(len(c)>=2 for r in R for c in r)
    common=set.intersection(*[set(r) for r in R])
    # families: D = all sub-families packing into a realization; count D and fibres
    D=set()
    for r in R:
        per=[[tuple(sorted(tuple(sorted(b)) for b in p if len(b)>=2)) for p in setparts(c)] for c in r]
        for combo in itertools.product(*per):
            D.add(tuple(sorted(g for t in combo for g in t)))
    ev=Counter()
    for f in D:
        used=Counter(x for g in f for x in g); rest=list((Counter(W)-used).elements())
        ev[tuple(sorted(rest+[sum(g) for g in f]))]+=1
    P[k]=poset(W,R); c=Counter(P[k][0])
    print(k,"realizations",len(R),"sum-free",sf,"reduced",red,"|M|",len(M),"common classes",len(common),"|D|",len(D),"elements",len(P[k][0]),"rank numbers",[c[i] for i in range(6)],"fibre sizes",sorted(Counter(ev.values()).items()))
    for r in sorted(R): print("    ",r)
for a,b in [('A9','A10'),('B9a','B9b'),('B9a','B10'),('B9b','B10'),('C9','C10'),('A9','B9a'),('B9a','C9')]:
    print(a,b,"isomorphic:",iso(P[a],P[b]))
print('--- Proposition 9.34')
P2={}
for k,(W,y) in {'P':((1,1,1,4,5,5,5,6),(3,10,15)),'Q':((1,1,1,1,4,5,5,5,6),(2,2,10,15))}.items():
    R=reals(W,y); M=set(g for r in R for c in r for m in range(2,len(c)+1) for g in itertools.combinations(c,m))
    D=set()
    for r in R:
        per=[[tuple(sorted(tuple(sorted(b)) for b in p if len(b)>=2)) for p in setparts(c)] for c in r]
        for combo in itertools.product(*per): D.add(tuple(sorted(g for t in combo for g in t)))
    P2[k]=poset(W,R); c=Counter(P2[k][0])
    print(k,"realizations",sorted(R),"sum-free",all(sum(g) not in W for g in M),"|M|",len(M),"|D|",len(D),"elements",len(P2[k][0]),"rank numbers",[c[i] for i in range(6)])
    if k=='P':
        G=(1,1,1); print("  C1",all(G in r and all(c.count(1)<=1 for c in r if c!=G) for r in R),"C2",all(sum(g)!=sum(h) for g in M if set(g)=={1} for h in M if set(h)!={1}))
    else: print("  C3 (all realizations standard):",all(r.count((1,1))==2 for r in R))
print("P,Q isomorphic:",iso(P2['P'],P2['Q']))
