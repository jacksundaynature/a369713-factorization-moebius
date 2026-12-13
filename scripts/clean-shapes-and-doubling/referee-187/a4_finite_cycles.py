"""Independent finite-base top-cycle witnesses for a=5,...,17."""
import json,itertools,random,time
from collections import defaultdict
import numpy as np
rng=random.Random(187054);P=1000003
nus=json.load(open('a4_nu.json'))['nu_row4_0_24']
def expansion(c):
 d={c[:2]:1} if c[0]==c[1] else {c[:2]:1,c[1]+c[0]:1}
 for m,ch in enumerate(c[2:],3):
  e=defaultdict(int)
  for w,v in d.items():e[w+ch]+=v;e[ch+w]+=(-1)**(m-2)*v
  d={w:v for w,v in e.items() if v}
 return d
out=[];t0=time.time()
for a in range(5,18):
 n=a+4
 words=[''.join('1' if i in bs else '0' for i in range(n)) for bs in itertools.combinations(range(n),4)]
 combs=sorted({''.join(sorted(w[:2]))+w[2:] for w in words})
 rng.shuffle(words);rng.shuffle(combs)
 words=words[:1400];combs=combs[:1400]
 basis={};row_indices=[];col_indices=[];det=1
 for k,c in enumerate(combs):
  d=expansion(c);v=np.array([d.get(w,0)%P for w in words],dtype=np.int64)
  for i,b in sorted(basis.items()):v=(v-v[i]*b)%P
  nz=np.flatnonzero(v)
  if len(nz):
   i=int(nz[0]);pivot=int(v[i]);basis[i]=v*pow(pivot,-1,P)%P
   row_indices.append(i);col_indices.append(k);det=det*pivot%P
  if len(row_indices)>abs(nus[a]):break
 record={'a':a,'nu':nus[a],'rank_lower':len(row_indices),'threshold_met':len(row_indices)>abs(nus[a]),'diagonal_product_mod':det,'words':[words[i] for i in row_indices],'combs':[combs[k] for k in col_indices]}
 out.append(record)
 print({k:v for k,v in record.items() if k not in ['words','combs']},'seconds',round(time.time()-t0,2),flush=True)
open('a4_finite_cycles.json','w').write(json.dumps(out,indent=2)+'\n')
print('Insufficient witnesses at a =', [q['a'] for q in out if not q['threshold_met']])
