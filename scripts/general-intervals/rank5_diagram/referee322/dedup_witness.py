from rederive import *
from types_ import kernel_vectors,type_from_values
V=((1,0,0,0,1,1,-2,-2,-1),(0,1,0,0,-2,-1,2,1,1),(0,0,1,0,-1,-1,1,1,0),(0,0,0,1,1,0,-1,-1,-1))
U=((2,0,0,0,0,0,-1,-2,0),(0,4,0,0,0,0,-1,0,-4),(0,0,2,0,0,0,-1,0,-2),(0,0,0,4,0,0,-1,-4,0),(0,0,0,0,4,0,-3,0,-4),(0,0,0,0,0,4,-3,-4,0))
m=(1,)*9
G=lambda s:tuple(s.count(chr(97+i)) for i in range(9))
E0=tuple(sorted(map(G,['ab','cd','ef','ghi'])))
E1=tuple(sorted(map(G,['ab','de','cgh','fi'])))
q=(2,1,1,1,2,1,1,1,1)
rec,cc,cl,key=recompute(m,V,E0,q,5)
# A small exact generic witness for U; no extra relation in the relevant box.
a=(102,10001,10002,101,10003,103,4,100,10000)
assert all(sum(x*y for x,y in zip(b,a))==0 for b in U)
recU,cU,clU,keyU=recompute(m,U,E0,a,5)
def pretty(f):return tuple(''.join(chr(97+i)*v for i,v in enumerate(g)) for g in f)
print('parent R',*[pretty(f) for f in rec['R']],sep='\n')
print('target R',*[pretty(f) for f in recU['R']],sep='\n')
print('target proper fibre ranks and sizes',[(sum(sum(g)-1 for g in ff[0]),len(ff)) for ff in recU['fibres']])

def matches(A,B):
 ca=collections.Counter(A);cb=collections.Counter(B);common=ca&cb
 aa=tuple((ca-common).elements());bb=tuple((cb-common).elements());result=set()
 for perm in set(it.permutations(bb)):
  rows=[tuple(x-y for x,y in zip(g,h)) for g,h in zip(aa,perm)]
  # Apply exactly the justified pruning in enum.cpp.
  if any(sum(max(x,0) for x in row)<2 or sum(max(-x,0) for x in row)<2 for row in rows):continue
  Z=extend(V,rows,9)
  if Z!=V and all(contains(U,b) for b in Z):result.add(Z)
 return result
for label,E in [('E0',E0),('E1',E1)]:
 print(label,'realization extensions equal to U:')
 for H in recU['R']:
  if H not in rec['R'] and U in matches(E,H):print(' H=',pretty(H))
# Also check all step-(b) pairs: none yields U from the parent.
by=collections.defaultdict(list)
for f in cc:
 rk=sum(sum(g)-1 for g in f)
 if 3<=rk<5:by[(key(f)[0],len(f))].append(f)
proper_exact=[]
for ff in by.values():
 for j,f in enumerate(ff):
  for h in ff[:j]:
   if key(f)!=key(h) and U in matches(f,h):proper_exact.append((pretty(f),pretty(h)))
print('proper extensions equal to U',proper_exact)
# Directly reconstruct the particular U-extension from E1 and give a smaller intermediate accessible from E0.
for H in recU['R']:
 if H not in rec['R']:
  print('new H',pretty(H),'E0 subspaces in U ranks',[len(z) for z in matches(E0,H)],'E1 subspaces in U ranks',[len(z) for z in matches(E1,H)])
EqY=(0,0,0,0,1,-1,0,1,-1)
EqZ=(0,0,0,0,2,2,-3,-2,-2)
Z=extend(V,[EqZ],9);assert len(Z)==5
recZ,cZ,clZ,keyZ=recompute(m,Z,E0,a,5)
print('intermediate rank',len(Z),'R count',len(recZ['R']))
byZ=collections.defaultdict(list)
for f in cZ:
 rk=sum(sum(g)-1 for g in f)
 if 3<=rk<5:byZ[(keyZ(f)[0],len(f))].append(f)
found=False
for ff in byZ.values():
 if found:break
 for j,f in enumerate(ff):
  if found:break
  for h in ff[:j]:
   if keyZ(f)==keyZ(h):continue
   for hh in set(it.permutations(h)):
    rows=[tuple(x-y for x,y in zip(g,t)) for g,t in zip(f,hh)]
    if all(contains(U,row) for row in rows) and extend(Z,rows,9)==U:
     print('second-step proper coincidence',pretty(f),pretty(h),'rank',sum(sum(g)-1 for g in f));found=True;break
   if found:break
assert not found
assert blind_key(recZ)==blind_key(recU)
print("OMITTED SPACE IS REDUNDANT: V+EqZ and U HAVE THE SAME TYPE")
