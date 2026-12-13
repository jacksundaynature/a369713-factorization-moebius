"""Small independent validation cases for the exact chain reduction."""
from topology import *

class FacePoset:
    def __init__(self,facets):
        faces=set()
        for f in facets:
            for k in range(1,len(f)+1):faces.update(combinations(sorted(f),k))
        self.p=sorted(faces,key=lambda x:(len(x),x)); self.N=len(self.p)
        self.up=[sum(1<<j for j,b in enumerate(self.p) if set(a)<=set(b)) for a in self.p]

rp2=[(1,2,3),(1,2,4),(1,3,5),(1,4,6),(1,5,6),(2,3,6),(2,4,5),(2,5,6),(3,4,5),(3,4,6)]
s2=list(combinations(range(4),3))
for name,facets,want in [('RP2',rp2,{1:(0,(2,))}),('sphere2',s2,{2:(1,())})]:
 P=FacePoset(facets); got=simplicial_homology(P,(1<<P.N)-1)
 assert got==want,(name,got,want)
 print(name,got)

# Enumerate labelled set partitions independently; then forget the labels.
def sums_by_set_partitions(W):
 out=set()
 def visit(k,blocks):
  if k==len(W):out.add(canon(blocks));return
  visit(k+1,blocks+[W[k]])
  for i in range(len(blocks)):
   b=blocks.copy(); b[i]=add(b[i],W[k]); visit(k+1,b)
 visit(0,[])
 return out

# Independent relation by fitting source vectors into target bins.
def refines(a,b):
 @lru_cache(None)
 def fit(k,res):
  if k==len(a):return all(not any(v) for v in res)
  for i,t in enumerate(res):
   if i and res[i-1]==t:continue
   if all(x<=y for x,y in zip(a[k],t)):
    rr=list(res);rr[i]=sub(t,a[k])
    if fit(k+1,canon(rr)):return True
  return False
 return fit(0,b)

nshape=npair=0
for n in range(2,7):
 for shape in intparts(n):
  if 1 not in shape:continue
  P=Poset(bottom(shape)); assert set(P.p)==sums_by_set_partitions(P.p[0])
  for i,a in enumerate(P.p):
   for j,b in enumerate(P.p):
    assert bool((P.up[i]>>j)&1)==refines(a,b),(shape,a,b)
    npair+=1
  # Direct integral full homology does not use the marked recurrence.
  direct=simplicial_homology(P,P.interval(0,P.top))
  m=math.factorial(n-1)
  for x in shape:m//=math.factorial(x)
  assert direct=={n-3:(m,())},(shape,direct,m)
  nshape+=1
print('Independent labelled partition / bin packing checks:',nshape,'shapes,',npair,'ordered pairs')
print('Direct full integral homology agrees:',nshape,'shapes')
print('raw stats',dict(RAW_STATS))
