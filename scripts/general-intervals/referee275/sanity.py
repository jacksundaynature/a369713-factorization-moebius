from obstruction import structure,direct
from verify import *
import json
A=structure('F1');f=direct(A,A)
M,R,lo,fr,sp=A
assert f is not None and len(set(f.values()))==len(M)
assert all((i in lo[j])==(f[i] in lo[f[j]]) for i in range(len(M)) for j in range(len(M)))
assert {tuple(sorted(M[f[M.index(g)]] for g in r)) for r in R}==set(R)
print('direct_search_self_check PASS')
# All finite data used in the report; these are recomputed outputs, not expected-count substitutes.
for file in ('verified.json','smaller_verified.json'):
 d=json.load(open(file))
 print('dataset',file)
 for name in ('O','F1','F2'):
  w=tuple(d[name]['w']); y=tuple(d[name]['y']);rr=realizations(w,y);mm=groups(rr)
  assert rr==tuple(tuple(tuple(g) for g in r) for r in d[name]['rs'])
  assert mm==set(tuple(g) for g in d[name]['M'])
  print(name,'blocks',len(w),'realizations',len(rr),'groups',len(mm),'P1_unordered',len(splits(w,y,rr)),'ranks',rank_counts(rr))
print('saved_data_recheck PASS')
