from engine import *
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form
rnd=Random(193)
for t in range(300):
 m=rnd.randrange(1,13); n=rnd.randrange(1,13)
 a=[[rnd.choice([0,0,0,-3,-2,-1,1,2,3]) for j in range(n)] for i in range(m)]
 cols=[{i:a[i][j] for i in range(m) if a[i][j]} for j in range(n)]
 r,tors=smith_sparse(cols,m)
 s=smith_normal_form(Matrix(a),domain=ZZ)
 diagonal=[abs(int(s[i,i])) for i in range(min(m,n)) if s[i,i]]
 assert r==len(diagonal) and tors==[x for x in diagonal if x>1]
print('PASS: 300 random integer matrices vs SymPy full Smith normal forms')
# Direct grouping membership checks, independent of blockwise refinement construction.
@lru_cache(None)
def group(source,target):
 if not target: return not source
 if len(source)<len(target): return False
 b=target[0]; types=list(Counter(source).items())
 for cnt in product(*(range(m+1) for v,m in types)):
  if not any(cnt): continue
  s=tuple(sum(c*v[k] for c,(v,m) in zip(cnt,types)) for k in range(len(b)))
  if s!=b: continue
  rem=tuple(v for c,(v,m) in zip(cnt,types) for _ in range(m-c))
  if group(tuple(sorted(rem)),target[1:]): return True
 return False
count=0
for shape in [(4,),(3,2),(2,2,1),(3,3),(4,2)]:
 P=Poset(shape)
 for i,u in enumerate(P.p):
  for j,v in enumerate(P.p):
   assert group(u,v)==bool((P.up[i]>>j)&1)
   count+=1
print('PASS:',count,'direct occurrence-grouping order comparisons')
