import sys,random,time
from itertools import product,permutations,combinations_with_replacement as cwr
from collections import Counter,defaultdict
def rel(W):
    c=Counter(W); B=list(c); m=[c[b] for b in B]; k=len(B); d=len(B[0])
    V=defaultdict(list)
    for a in product(*[range(q+1) for q in m]):
        V[tuple(sum(a[i]*B[i][j] for i in range(k)) for j in range(d))].append(a)
    R=[]
    for l in V.values():
        for a in l:
            for b in l:
                if a<b and any(a) and not any(p and q for p,q in zip(a,b)) and tuple(p+q for p,q in zip(a,b))!=tuple(m): R.append((a,b))
    best=None
    for p in permutations(range(k)):
        mm=tuple(m[i] for i in p)
        if list(mm)!=sorted(mm,reverse=True): continue
        t=(mm,tuple(sorted(tuple(sorted((tuple(a[i] for i in p),tuple(b[i] for i in p)))) for a,b in R)))
        if best is None or t<best: best=t
    return best
def parts(l):
    if not l: yield []; return
    h,*t=l
    for p in parts(t):
        yield [[h]]+p
        for i in range(len(p)): yield p[:i]+[[h]+p[i]]+p[i+1:]
def merges(P): return {tuple(sorted(tuple(map(sum,zip(*g))) for g in p)) for p in parts(list(P))}
def poset(W):
    E=sorted(merges(tuple(sorted(W)))); up={e:merges(e) for e in E}; return [[b in up[a] for b in E] for a in E]
def cols(M):
    n=len(M); c=[(sum(M[i]),sum(r[i] for r in M)) for i in range(n)]
    for _ in range(4):
        c=[hash((c[i],tuple(sorted(c[j] for j in range(n) if M[i][j])),tuple(sorted(c[j]for j in range(n) if M[j][i])) )) for i in range(n)]
    return c
def iso(A,ca,B,cb):
    n=len(A); cnt=Counter(ca); o=sorted(range(n),key=lambda i:(cnt[ca[i]],ca[i]))
    f={}; used=set()
    def go(t):
        if t==n: return True
        i=o[t]
        for j in range(n):
            if j not in used and cb[j]==ca[i] and all(A[i][k]==B[j][f[k]] and A[k][i]==B[f[k]][j] for k in f):
                f[i]=j; used.add(j)
                if go(t+1): return True
                del f[i]; used.discard(j)
        return False
    return go(0)
from itertools import chain
T={}
def put(W):
    r=rel(W)
    if r not in T: T[r]=W
t0=time.time()
for d,h in [(1,13),(2,4),(3,2),(4,1)]:
    vs=[v for v in product(range(h+1),repeat=d) if any(v)]
    if d==2: vs=[v for v in vs if sum(v)<=6]
    for W in cwr(vs,5): put(W)
    print(d,h,len(vs),len(T),round(time.time()-t0),flush=True)
random.seed(7)
for _ in range(400000):
    d=random.choice([2,3,4]); h=random.choice([1,2]); g=[]
    while len(g)<5:
        u=random.random()
        if g and u<.15: v=random.choice(g)
        elif len(g)>1 and u<.5:
            q=[random.choice(g) for _ in range(random.choice([2,3]))]; v=tuple(map(sum,zip(*q)))
        elif len(g)>1 and u<.8:
            p=random.sample(g,2); q=random.choice(g); v=tuple(a+b-c for a,b,c in zip(*p,q))
            if min(v)<0: continue
        else: v=tuple(random.randint(0,h) for _ in range(d))
        if any(v): g.append(v)
    put(g)
print('types',len(T),round(time.time()-t0),flush=True)
cl=[]
for r,W in T.items():
    M=poset(W); c=cols(M); key=(len(M),tuple(sorted(c)))
    for C in cl:
        if C[0]==key and iso(M,c,C[1],C[2]): C[3].append(W); break
    else: cl.append([key,M,c,[W]])
print('classes',len(cl),[C[3] for C in cl if len(C[3])>1],round(time.time()-t0))
