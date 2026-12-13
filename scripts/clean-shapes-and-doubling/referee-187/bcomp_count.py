import json,sys

def poset(W):
 W=tuple(sorted(W)); seen={W}; todo=[W]; covers={}
 while todo:
  p=todo.pop(); qs=set()
  for i in range(len(p)):
   for j in range(i+1,len(p)):
    q=tuple(sorted([p[k] for k in range(len(p)) if k not in (i,j)]+[tuple(a+b for a,b in zip(p[i],p[j]))]))
    qs.add(q)
    if q not in seen: seen.add(q);todo.append(q)
  covers[p]=qs
 P=sorted(seen,key=lambda p:(-len(p),p)); ix={p:i for i,p in enumerate(P)}
 up=[set() for p in P]
 for p in reversed(P):
  i=ix[p]
  for q in covers[p]:
   j=ix[q];up[i].add(j);up[i].update(up[j])
 return P,up

def shape(s):return tuple(tuple(int(i==j) for j in range(len(s))) for i,a in enumerate(s) for z in range(a))
if __name__=='__main__':
 for s in [(7,2),(4,2,2),(2,2,2,2)]:
  P,up=poset(shape(s)); counts=[0]*len(P)
  for i in range(len(P)-2,0,-1):counts[i]=1+sum(counts[j] for j in up[i] if j<len(P)-1)
  print(s,len(P),sum(counts),flush=True)
