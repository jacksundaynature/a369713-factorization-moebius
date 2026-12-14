import json,collections,sys
sys.setrecursionlimit(20000)

def make(sh):
 d=len(sh);bottom=tuple(sorted(tuple(int(i==j) for j in range(d)) for i,a in enumerate(sh) for _ in range(a)))
 seen={bottom};todo=[bottom];edges={}
 for p in todo:
  dest=set()
  for i in range(len(p)):
   for j in range(i+1,len(p)):
    q=tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(tuple(a+b for a,b in zip(p[i],p[j])),)))
    dest.add(q)
    if q not in seen:seen.add(q);todo.append(q)
  edges[p]=dest
 nodes=sorted(seen,key=lambda p:(-len(p),p));ids={p:i for i,p in enumerate(nodes)}
 cover=[sorted(ids[q] for q in edges[p]) for p in nodes];N=len(nodes)
 reach=[0]*N
 for i in reversed(range(N)):
  for j in cover[i]:reach[i]|=(1<<j)|reach[j]
 return nodes,cover,reach

def bits(b):
 while b:
  s=b&-b;yield s.bit_length()-1;b-=s

def hk(adj,N):
 L=[-1]*N;R=[-1]*N;dist=[0]*N
 def dfs(u):
  for v in adj[u]:
   w=R[v]
   if w<0 or (dist[w]==dist[u]+1 and dfs(w)):
    L[u]=v;R[v]=u;return True
  dist[u]=-1;return False
 while True:
  q=collections.deque()
  for u in range(N):
   dist[u]=0 if L[u]<0 else -1
   if L[u]<0:q.append(u)
  found=False
  while q:
   u=q.popleft()
   for v in adj[u]:
    w=R[v]
    if w<0:found=True
    elif dist[w]<0:dist[w]=dist[u]+1;q.append(w)
  if not found:break
  if not sum(dfs(u) for u in range(N) if L[u]<0):break
 return L,R

rows=[]
for l in open('ranks30.jsonl'):
 r=json.loads(l)
 if sum(r['shape'])<=8:rows.append(r)
with open('posets8.jsonl','w') as f:
 for row in rows:
  sh=row['shape'];n=sum(sh);nodes,cover,reach=make(sh);N=len(nodes)
  W=[0]*(n+1);D=collections.defaultdict(lambda:collections.Counter())
  for p in nodes:W[len(p)]+=1;D[len(p)][len(set(p))]+=1
  assert W==row['W']
  adj=[list(bits(b)) for b in reach];L,R=hk(adj,N);width=N-sum(v>=0 for v in L)
  zl={u for u in range(N) if L[u]<0};zr=set();q=list(zl)
  for u in q:
   for v in adj[u]:
    if L[u]==v or v in zr:continue
    zr.add(v)
    if R[v]>=0 and R[v] not in zl:zl.add(R[v]);q.append(R[v])
  anti=sorted(zl-zr);anti_bits=sum(1<<i for i in anti)
  assert len(anti)==width and all(not(reach[i]&anti_bits) for i in anti)
  assert width==max(W)
  mu=[0]*N;mu[0]=1;lower_sum=[0]*N
  for i in range(N):
   if i:mu[i]=-lower_sum[i]
   for j in adj[i]:lower_sum[j]+=mu[i]
  whit=[0]*n
  for p,m in zip(nodes,mu):whit[n-len(p)]+=m
  rec={'shape':sh,'size':N,'W':W,'width':width,'antichain':anti,'matching':[[i,v] for i,v in enumerate(L) if v>=0],'whitney':whit,'distinct':D}
  f.write(json.dumps(rec)+'\n');f.flush();print(sh,N,width,flush=True)
