from attack import *
from local_maps import main
main()
a=interval((3,4,4,4,5),(8,12));b=interval((1,1,3,3,5),(6,7));c=interval((1,2,3,4,4,6,6),(5,7,14))
for name,p in [('6.2',a),('9.7',b),('9.14',c)]:
    print('example',name,'elements',len(p['zs']),'ranks',list(Counter(p['rank']).values()),'realizations',len(p['rs']))
    assert iso(p,p) is not None
assert iso(a,b) is None
print('equal_rank_profile_nonisomorphism PASS')
# Direct enumeration of all multiset partitions and MITM must agree.
cnt=0
for n in range(2,7):
    for w in combinations_with_replacement(range(1,4),n):
        by=defaultdict(set)
        for part in partitions(w):by[value(part)].add(part)
        for y,rs in by.items():
            assert set(realize(w,y))==rs;cnt+=1
print('realization_enumerators_agree',cnt,'PASS')
w=(1,1,1,1,100,100,200,200,300);y=(103,400,401)
p=interval(w,y);q=interval(tuple(sorted(w+(1,))),(2,102,400,401))
assert iso(p,q) is not None
assert resolution_signature(p)==resolution_signature(q)
print('example_6.1','elements',len(p['zs']),len(q['zs']),'realizations',len(p['rs']),len(q['rs']),'resolution_invariant PASS')
p=interval((1,)*5,(5,));q=interval((1,)*6,(2,4))
assert iso(p,q) is None
print('k5_negative_control',len(p['zs']),len(q['zs']),'PASS')
