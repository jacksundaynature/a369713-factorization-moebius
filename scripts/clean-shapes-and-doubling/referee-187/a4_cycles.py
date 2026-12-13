"""Fresh path-cycle pairing construction. No supplied witness or programs used."""
import random,json,itertools,time
import numpy as np
rng=random.Random(18704)
def bits(n,b):
 w=[0]*n
 for i in rng.sample(range(n),b):w[i]=1
 return tuple(w)
def prefixes(w):
 out=[0]
 for v in w:out.append(out[-1]+v)
 return out
def pairing(w,comb):
 n=len(w); wp=prefixes(w); cp=prefixes(comb)
 d=[int(wp[l+2]-wp[l]==cp[2]) for l in range(n-1)]
 for m in range(3,n+1):
  sign=(-1)**(m-2)
  d=[(sign*d[l+1]+d[l]) if wp[l+m]-wp[l]==cp[m] else 0 for l in range(n-m+1)]
 return d[0]
def brute(w):
 n=len(w); out={}
 for perm in itertools.permutations(range(n-1)):
  edges=set(); comb=[]; valid=True
  for e in perm:
   edges.add(e); l=min(edges); r=max(edges)
   if len(edges)!=r-l+1:valid=False;break
   comb.append(sum(w[l:r+2]))
  if valid:
   sign=(-1)**sum(perm[i]>perm[j] for i in range(n-1) for j in range(i+1,n-1))
   key=tuple(comb);out[key]=out.get(key,0)+sign
 return out
small=bits(8,4); exact=brute(small)
small_n=0
for bs in itertools.combinations(range(8),4):
 c=tuple(int(i in bs) for i in range(8)); key=tuple(prefixes(c)[2:])
 assert pairing(small,c)==exact.get(key,0);small_n+=1
n=22;b=4;N=380
words=[];combs=[]
while len(words)<N:
 w=bits(n,b)
 if w not in words:words.append(w)
while len(combs)<N:
 w=bits(n,b);w=tuple(sorted(w[:2]))+w[2:]
 if w not in combs:combs.append(w)
t0=time.time()
m=np.array([[pairing(w,c) for c in combs] for w in words],dtype=np.int64)
print('matrix built',m.shape,'seconds',time.time()-t0,flush=True)
p=1000003;basis={};ri=[];ci=[]
for i,row in enumerate(m):
 v=row.copy()%p
 for c,q in sorted(basis.items()):v=(v-v[c]*q)%p
 nz=np.flatnonzero(v)
 if len(nz):
  c=int(nz[0]);v=v*pow(int(v[c]),-1,p)%p;basis[c]=v;ri.append(i);ci.append(c)
 if len(ri)>=110:break
assert len(ri)>=110
# Independently evaluate determinant of the selected square matrix.
a=m[np.ix_(ri,ci)].copy()%p;det=1
for c in range(len(ri)):
 pivot=next(i for i in range(c,len(ri)) if a[i,c])
 if pivot!=c:a[[c,pivot]]=a[[pivot,c]];det=-det
 u=int(a[c,c]);det=det*u%p
 for r in range(c+1,len(ri)):a[r]=(a[r]-int(a[r,c])*pow(u,-1,p)%p*a[c])%p
assert det!=0
out={'prime':p,'rank_lower':len(ri),'det_mod':det,'rows_generated':N,'columns_generated':N,'selected_row_indices':ri,'selected_column_indices':ci,'words':[''.join(map(str,words[i])) for i in ri],'combs':[''.join(map(str,combs[i])) for i in ci],'small_word':''.join(map(str,small)),'small_edge_permutations':5040,'small_combs':small_n,'seconds':time.time()-t0}
open('a4_cycles.json','w').write(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k not in ['words','combs','selected_row_indices','selected_column_indices']})
