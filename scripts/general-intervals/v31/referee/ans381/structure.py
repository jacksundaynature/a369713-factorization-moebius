"""Small exact certificates for the structural arguments in the report."""
from independent import *

def glue(f):
    mp={(1,1):(1,2),(1,2):(1,1),(1,1,2):(1,1,2)}
    return family(mp[g] for g in f)

K=family([(1,1),(1,1,2)])
L=family([(1,2),(1,1,2)])
bs,bt=branch(K),branch(L)
assert len(bs)==len(bt)==7
assert {glue(f) for f in bs}==bt
assert all({glue(h) for h in lower_covers(f)}==lower_covers(glue(f)) for f in bs)
print('Gluing {aa,aab} -> {ab,aab}: seven states, all covers pass.')
print('The non-class atom ab maps to the loop aa.')
print('Rank-two upper-cover counts of the two source atoms:',
      [(atom,sum((atom,) in lower_covers(f) for f in bs if rank(f)==2))
       for atom in [(1,1),(1,2)]])
assert len(local_families((1,1,1,2)))==7
assert len(local_families((1,1,1,1,2)))==12
assert len(local_families((1,2,3,4)))==15
assert 7*15*5**5==328125
assert 12*5**6==187500
assert 328125+187500-2==515623
assert 7*5**4+15*4*5**3-2==11873
print('All branch family-count formulas pass.')

logs=[]
for i in range(5):
    line=(HERE/('U2_covers_'+str(i)+'.log')).read_text().splitlines()[0].split()
    assert line[-2:]==['all','pass']
    assert line[1:3]==['family','indices'] and line[5]=='families' and line[7]=='covers'
    logs.append((int(line[3]),int(line[4]),int(line[6]),int(line[8])))
assert logs[0][0]==0 and logs[-1][1]==515623
assert all(logs[i][1]==logs[i+1][0] for i in range(4))
assert sum(t[2] for t in logs)==515623
assert sum(t[3] for t in logs)==4809374
print('Cover chunks contiguous and complete: 515623 families, 4809374 covers.')
