import json
from bcomp_exact import run_case,Complex,verify_d2
from bcomp_count import shape,poset
from bcomp_exact import chains
# Independent standard-complex validation for free and torsion output.
from itertools import combinations
facets=[(0,1,2),(0,1,3),(0,2,4),(0,3,5),(0,4,5),(1,2,5),(1,3,4),(1,4,5),(2,3,4),(2,3,5)]
def faces(fs):
 return {k:sorted(set(c for f in fs for c in combinations(f,k+1))) for k in range(-1,len(fs[0]))}
R=Complex(faces(facets)).run();assert R.groups=={1:{'free':0,'torsion':[2]}}
S=Complex(faces(list(combinations(range(4),3)))).run();assert S.groups=={2:{'free':1,'torsion':[]}}
for cs in [faces(facets),faces(list(combinations(range(4),3)))]:verify_d2(cs)
print(json.dumps({'validation':'RP2 and S2 exact integral boundary tests passed'}),flush=True)
for s in [(0,2),(1,2)]:
 # Outside m>=2: compute endpoints directly, without applying (24).
 P,up=poset(shape(s));C=Complex(chains(up,range(1,len(P)-1))).run()
 print(json.dumps({'endpoint_shape':s,'Z':C.groups}),flush=True)
cases=[(a,2) for a in range(2,8)]+[(1,1,2),(2,1,2),(3,1,2),(4,1,2),(2,2,2),(3,2,2),(4,2,2),(2,2,2,2),(1,1,1,2),(2,1,1,2)]
for s in cases:print(json.dumps(run_case(s)),flush=True)
a=(1,0,0);b=(0,1,0);c=(1,1,0);x=(0,0,1)
for label,U in [('abc',[a,b,c]),('aabc',[a,a,b,c]),('aabbc',[a,a,b,b,c])]:
 print(json.dumps(run_case(label,U+[x,x])),flush=True)
