import engine as E
import engine_plain as B
from random import Random
from itertools import combinations
r=Random(3193)
for t in range(100):
 n=r.randrange(2,10)
 fs={()}
 for j in range(r.randrange(1,15)):
  facet=tuple(i for i in range(n) if r.randrange(2))
  for k in range(1,len(facet)+1): fs.update(combinations(facet,k))
 faces=[sorted(x for x in fs if len(x)==k) for k in range(1,max(map(len,fs))+1)]
 assert E.homology(faces)==B.homology(faces),(t,faces,E.homology(faces),B.homology(faces))
print('PASS: streamed clearing engine agrees with full-boundary engine on 100 random simplicial complexes')
P=E.Poset((4,4)); v=P.idx[((2,2),(2,2))]
a=E.analyze(P,0,v,True); b=B.analyze(P,0,v,True)
assert a==b
print('PASS: full RP2-torsion witness agrees')
