"""Independent vector refinement enumerator and integral simplicial homology.
Order is built by refining each target block separately and taking multiset union.
No binary-merge reachability and no code from the author's work directory is used.
"""
from functools import lru_cache
from itertools import product
from collections import Counter, defaultdict
import time, json, sys, resource, signal

@lru_cache(None)
def partitions(total):
    total=tuple(total)
    vectors=[v for v in product(*(range(x+1) for x in total)) if any(v)]
    out=[]
    def rec(rem, start, acc):
        if not any(rem): out.append(tuple(acc)); return
        for k in range(start,len(vectors)):
            v=vectors[k]
            if all(a<=b for a,b in zip(v,rem)):
                rec(tuple(b-a for a,b in zip(v,rem)),k,acc+[v])
    rec(total,0,[])
    return tuple(out)

def popcount(m): return bin(m).count("1")

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

class Poset:
    def __init__(self,shape):
        self.shape=tuple(shape)
        self.p=sorted(partitions(self.shape),key=lambda p:(-len(p),p))
        self.idx={p:i for i,p in enumerate(self.p)}
        n=len(self.p); self.down=[0]*n; self.up=[0]*n
        for j,p in enumerate(self.p):
            refined={()}
            for block in p:
                refined={tuple(sorted(a+b)) for a in refined for b in partitions(block)}
            for q in refined:
                i=self.idx[q]; self.down[j]|=1<<i; self.up[i]|=1<<j
        self.strict=sum(popcount(m)-1 for m in self.down)
    def middle(self,i,j): return self.up[i]&self.down[j]&~((1<<i)|(1<<j))
    def rank(self,i,j): return len(self.p[i])-len(self.p[j])
    def mobius(self,i,j):
        mu={i:1}
        for k in bits(self.up[i]&self.down[j]&~(1<<i)):
            mu[k]=-sum(mu.get(t,0) for t in bits(self.down[k]&~(1<<k)))
        return mu[j]
    def strong_core(self,mask):
        # Delete a vertex whose link is a cone, identified in the comparability graph.
        # A cone vertex need not be a greatest lower or least upper element.
        while popcount(mask)>1:
            changed=False
            for x in bits(mask):
                neigh=(self.up[x]|self.down[x])&mask
                for y in bits(neigh&~(1<<x)):
                    if not (neigh & ~(self.up[y]|self.down[y])):
                        mask&=~(1<<x); changed=True; break
                if changed: break
            if not changed: break
        return mask
    def faces(self,mask):
        ans=[]
        def visit(t,available):
            if len(ans)<len(t): ans.append([])
            ans[len(t)-1].append(t)
            for x in bits(available):
                visit(t+(x,),available & self.up[x] & ~((1<<(x+1))-1))
        for x in bits(mask): visit((x,),mask & self.up[x] & ~((1<<(x+1))-1))
        return ans

def smith_sparse(columns,nrows):
    # Integer row/column equivalences: Schur complements at +/-1 entries.
    # Residual matrix has no units; use a separate dense Smith implementation.
    cols=[dict(c) for c in columns]
    rows=[set() for _ in range(nrows)]
    for j,c in enumerate(cols):
        for i in c: rows[i].add(j)
    import heapq
    heap=[]
    for j,c in enumerate(cols):
        for i,a in c.items():
            if abs(a)==1: heapq.heappush(heap,((len(c)-1)*(len(rows[i])-1),i,j))
    rank=0
    while heap:
        _,i,j=heapq.heappop(heap)
        c=cols[j]
        if abs(c.get(i,0))!=1: continue
        # Choosing an old cost does not affect correctness.
        a=c[i]; others=list(rows[i]-{j})
        for k in others:
            ck=cols[k]; b=ck[i]*a
            for r,v in c.items():
                old=ck.get(r,0); val=old-b*v
                if val:
                    ck[r]=val; rows[r].add(k)
                    if abs(val)==1: heapq.heappush(heap,((len(ck)-1)*(len(rows[r])-1),r,k))
                else:
                    ck.pop(r,None); rows[r].discard(k)
        for r in c: rows[r].discard(j)
        cols[j]={}; rank+=1
    active=[c for c in cols if c]
    if not active: return rank,[]
    used=sorted(set().union(*(set(c) for c in active))); rid={v:i for i,v in enumerate(used)}
    from sympy import zeros, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    mat=zeros(len(used),len(active))
    for j,c in enumerate(active):
        for i,a in c.items(): mat[rid[i],j]=a
    snf=smith_normal_form(mat,domain=ZZ)
    factors=[abs(int(snf[i,i])) for i in range(min(snf.shape)) if snf[i,i]]
    return rank+len(factors),[v for v in factors if v>1]

def simple_connected(faces):
    if not faces: return False,0
    vertices=[v[0] for v in faces[0]]
    if len(vertices)==1: return True,0
    parent={v:v for v in vertices}
    def root(v):
        while parent[v]!=v: v=parent[v]
        return v
    edges=faces[1] if len(faces)>1 else []
    killed=set()
    for e in edges:
        a,b=map(root,e)
        if a!=b: parent[a]=b; killed.add(e)
    if len({root(v) for v in vertices})>1: return False,len(edges)-len(killed)
    triangles=faces[2] if len(faces)>2 else []
    changed=True
    while changed:
        changed=False
        for a,b,c in triangles:
            remaining=[e for e in [(a,b),(a,c),(b,c)] if e not in killed]
            if len(remaining)==1: killed.add(remaining[0]); changed=True
    left=len(edges)-len(killed)
    return left==0,left

def streamed_boundary(columns):
    # Integer column reduction with unit pivots, followed by a residual Smith form.
    # Pivot chronology is triangular, so the selected row columns can be cleared
    # in the next boundary using the chain identity d*d=0.
    import heapq
    pivots={}; chronology={}; deferred=[]
    def reduce(c):
        queue=[(chronology[r],r) for r in c if r in pivots]
        heapq.heapify(queue)
        while queue:
            _,r=heapq.heappop(queue)
            if r not in c: continue
            pc=pivots[r]; a=c[r] # pivot column is normalized to +1
            for z,v in pc.items():
                old=c.get(z,0); new=old-a*v
                if new:
                    c[z]=new
                    if not old and z in pivots: heapq.heappush(queue,(chronology[z],z))
                else: c.pop(z,None)
        return c
    def insert(c):
        for r,v in c.items():
            if abs(v)==1:
                if v==-1: c={z:-a for z,a in c.items()}
                chronology[r]=len(pivots); pivots[r]=c
                return True
        return False
    for c in columns:
        c=reduce(c)
        if c and not insert(c): deferred.append(c)
    changed=True
    while changed and deferred:
        changed=False; pending=[]
        for c in deferred:
            c=reduce(c)
            if c:
                if insert(c): changed=True
                else: pending.append(c)
        deferred=pending
    rank=len(pivots); tors=[]
    if deferred:
        rows=sorted(set().union(*(set(c) for c in deferred))); ids={r:i for i,r in enumerate(rows)}
        extra,tors=smith_sparse([{ids[r]:a for r,a in c.items()} for c in deferred],len(rows))
        rank+=extra
    return rank,tors,set(pivots)

def homology(faces):
    if not faces: return {'betti':{'-1':1},'torsion':{},'f':[],'ranks':[]}
    f=list(map(len,faces)); ranks=[0]*len(f); tors={}; clear=set()
    for k in range(len(faces)-1,0,-1):
        lookup={s:i for i,s in enumerate(faces[k-1])}
        columns=({lookup[s[:i]+s[i+1:]]:(-1)**i for i in range(len(s))} for j,s in enumerate(faces[k]) if j not in clear)
        rank,nonunits,clear=streamed_boundary(columns); ranks[k]=rank
        if nonunits: tors[str(k-1)]=nonunits
    ranks[0]=1
    betti={str(k):f[k]-ranks[k]-(ranks[k+1] if k+1<len(ranks) else 0) for k in range(len(f))}
    return {'betti':{k:v for k,v in betti.items() if v},'torsion':tors,'f':f,'ranks':ranks}

def analyze(P,i,j,raw=False):
    mask=P.middle(i,j); core=mask if raw else P.strong_core(mask)
    faces=P.faces(core); h=homology(faces)
    h.update({'closed_size':popcount(mask)+2,'core_vertices':popcount(core),'rank':P.rank(i,j),'mu':P.mobius(i,j)})
    chi=-1+sum((-1)**k*n for k,n in enumerate(h['f']))
    assert chi==h['mu'],(P.shape,i,j,chi,h)
    h['pi1'],h['pi1_remaining']=simple_connected(faces)
    return h

def audit(shape,path):
    start=time.monotonic(); P=Poset(shape); cache={}; bad=[]; pi_bad=[]; rank_counts=Counter(); records=[]; maxfaces=0
    print('BUILT',shape,len(P.p),P.strict,flush=True)
    for j in range(len(P.p)):
        for i in bits(P.down[j]&~(1<<j)):
            r=P.rank(i,j); rank_counts[r]+=1; mask=P.middle(i,j); core=P.strong_core(mask)
            if core not in cache:
                faces=P.faces(core); h=homology(faces); h['pi1'],h['pi1_remaining']=simple_connected(faces); cache[core]=h
            h=cache[core]; maxfaces=max(maxfaces,sum(h['f']))
            chi=-1+sum((-1)**k*n for k,n in enumerate(h['f']))
            assert chi==P.mobius(i,j)
            if any(int(k)!=r-2 for k in h['betti']) or h['torsion']: bad.append({'i':i,'j':j,'rank':r,**h})
            if r>=4 and not h['pi1']: pi_bad.append([i,j,h['pi1_remaining']])
        if j%50==0: print('PROGRESS',shape,j,'bad',len(bad),'pi',len(pi_bad),'cache',len(cache),'seconds',round(time.monotonic()-start,2),flush=True)
    result={'shape':shape,'elements':len(P.p),'strict_intervals':P.strict,'rank_counts':dict(rank_counts),'bad':bad,'pi_bad':pi_bad,'distinct_cores':len(cache),'max_core_faces':maxfaces,'seconds':time.monotonic()-start,'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    with open(path,'w') as f: json.dump(result,f,indent=2)
    print('DONE',path,{k:v for k,v in result.items() if k not in ['bad','pi_bad']},'bad',len(bad),'pi',len(pi_bad),flush=True)
    return P,result

if __name__=='__main__':
    signal.alarm(1100)
    shape=tuple(map(int,sys.argv[1].split(',')))
    audit(shape,sys.argv[2])
