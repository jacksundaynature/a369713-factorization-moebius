# definition-only check of the unconnected pair; no import from the other programs
from collections import Counter,defaultdict
from itertools import combinations
def key(c): return tuple(sorted(c))
def interval(W,y):
    W=key(W);y=key(y)
    lev=[{W}];up={}
    while len(next(iter(lev[-1])))>len(y):
        nx=set()
        for Z in lev[-1]:
            s=set()
            for i,j in combinations(range(len(Z)),2):
                s.add(key(Z[:i]+Z[i+1:j]+Z[j+1:]+(Z[i]+Z[j],)))
            up[Z]=s;nx|=s
        lev.append(nx)
    good={y};lv=[{y}]
    for L in reversed(lev[:-1]):
        g={Z for Z in L if up[Z]&good};lv.append(g);good=good|g
    return lv[::-1],{Z:up[Z]&good for Z in good if Z!=y}
def reals(W,y):
    # partitions of the multiset W into classes with sum multiset y
    out=set()
    def rec(rem,ys,cur):
        if not rem: 
            if not ys: out.add(tuple(sorted(cur)))
            return
        f=rem[0];rest=rem[1:]
        for k in range(len(rest)+1):
            for c in set(combinations(rest,k)):
                s=f+sum(c)
                if s in ys:
                    r=list(rest)
                    for v in c:r.remove(v)
                    y2=list(ys);y2.remove(s);rec(tuple(r),tuple(y2),cur+[(f,)+c])
    rec(key(W),key(y),[]);return out
def graph(W,y):
    lv,up=interval(W,y);E=[Z for L in lv for Z in L];ix={Z:i for i,Z in enumerate(E)}
    return E,ix,[set(ix[u] for u in up.get(Z,())) for Z in E],[len(L) for L in lv]
def isos(A,B,ca,cb,first=False,cap=10**6):
    n=len(A);
    def ad(G):
        d=[set() for _ in G]
        for i,s in enumerate(G):
            for j in s:d[j].add(i)
        return d
    dA,dB=ad(A),ad(B);res=[]
    def ref(h1,h2):
        while True:
            f=lambda G,d,h:[(h[i],tuple(sorted(h[j] for j in G[i])),tuple(sorted(h[j] for j in d[i]))) for i in range(n)]
            a,b=f(A,dA,h1),f(B,dB,h2)
            if Counter(a)!=Counter(b): return None
            m={k:i for i,k in enumerate(sorted(set(a)))};a=[m[x] for x in a];b=[m[x] for x in b]
            if len(m)==len(set(h1)): return a,b
            h1,h2=a,b
    def rec(h1,h2):
        r=ref(h1,h2)
        if r is None: return
        h1,h2=r;c=defaultdict(list)
        for i,x in enumerate(h1):c[x].append(i)
        m=[v for v in c.values() if len(v)>1]
        if not m:
            inv={x:i for i,x in enumerate(h2)};p=[inv[x] for x in h1]
            if all({p[j] for j in A[i]}==B[p[i]] for i in range(n)): res.append(p)
            return
        v=min(m,key=len)[0]
        for w in [i for i in range(n) if h2[i]==h1[v]]:
            g1=[2*x for x in h1];g2=[2*x for x in h2];g1[v]+=1;g2[w]+=1;rec(g1,g2)
            if first and res: return
    m={k:i for i,k in enumerate(sorted(set(ca)|set(cb)))};rec([m[x] for x in ca],[m[x] for x in cb]);return res
P=[([1,2,2,3,5,5,5,5,6,6,8,9,9],[4,7,10,12,15,18],(5,2,8)),([1,3,8,8,8,8,9,9,12,13,13,15],[16,19,21,24,27],(8,3,13))]
def merge(W,*gs):
    W=list(W)
    for g in gs:
        for v in g:W.remove(v)
    return key(W+[sum(g) for g in gs])
G=[]
for W,y,(c,x,e) in P:
    R=reals(W,y);print('W',W,'y',y,'realizations',len(R))
    for r in sorted(R):print('   ',r)
    print('   common classes',set.intersection(*[set(r) for r in R]),'sizes',{len(W)-len(y)})
    M=set(tuple(sorted(s)) for r in R for C in r for k in range(2,len(C)+1) for s in combinations(C,k))
    print('   sum-free',not any(sum(g) in W for g in M),'reduced',all(len(C)>1 for r in R for C in r),'c^2xe in M',tuple(sorted((c,c,x,e))) in M)
    E,ix,up,sz=graph(W,y);t=ix[merge(W,(c,c,c),(x,e))];assert t==ix[merge(W,(c,c),(c,x,e))]
    G.append((W,E,ix,up,sz,t,ix[merge(W,(x,e))],[ix[merge(W,(c,x))],ix[merge(W,(c,e))]],M));print('   |P|',len(E),sz)
a,b=G
col=lambda g,mark=None:[(sum(g[1][i])*0+len(g[1][i])-min(map(len,g[1])),i==g[5],i==mark) for i in range(len(g[1]))]
al=isos(a[3],b[3],col(a),col(b));print('isos with t->t',len(al))
pl=lambda g:[(len(z)-min(map(len,g[1])),0,0) for z in g[1]]
allI=isos(a[3],b[3],pl(a),pl(b));print('all isos',len(allI),'preserving t',sum(p[a[5]]==b[5] for p in allI),'preserving mark',sum(p[a[5]]==b[5] and p[a[6]]==b[6] for p in allI),'image of mark',Counter(b[1][p[a[6]]]==b[1][b[6]] for p in allI))
sim=[{g[2][merge(g[0],m)]:m for m in g[8]} for g in G]
p=min(allI,key=lambda p:sum((i in sim[0])!=(p[i] in sim[1]) for i in range(len(p))))
print('simple/non-simple changes (fewest over isos):',[(sim[0].get(i),b[1][p[i]]) for i in range(len(p)) if (i in sim[0])!=(p[i] in sim[1])])
print('simple->simple:',{sim[0][i]:sim[1][p[i]] for i in sorted(sim[0],key=lambda i:(len(sim[0][i]),sim[0][i])) if p[i] in sim[1]})
print('counts simple',len(sim[0]),len(sim[1]))
print(b[0])
