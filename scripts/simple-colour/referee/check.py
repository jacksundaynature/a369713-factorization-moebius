"""Independent coarsening-poset and integral boundary-matrix checks."""
import collections, functools, heapq, itertools, json, math, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def canon(blocks):
    return tuple(sorted(blocks))

def add(a, b):
    return tuple(x+y for x,y in zip(a,b))

def merges(p):
    return {canon([p[t] for t in range(len(p)) if t not in (i,j)] + [add(p[i],p[j])])
            for i in range(len(p)) for j in range(i+1,len(p))}

class Poset:
    def __init__(self, W):
        self.W = canon(W)
        seen, todo, covers = {self.W}, [self.W], {}
        while todo:
            p = todo.pop()
            covers[p] = merges(p)
            for q in covers[p] - seen:
                seen.add(q); todo.append(q)
        self.p = sorted(seen, key=lambda p:(-len(p),p))
        self.index = {p:i for i,p in enumerate(self.p)}
        self.up = [set() for p in self.p]
        self.covers = [[self.index[q] for q in covers[p]] for p in self.p]
        for i in reversed(range(len(self.p))):
            for j in self.covers[i]:
                self.up[i].add(j); self.up[i].update(self.up[j])
        assert self.p[0] == self.W and len(self.p[-1]) == 1

    def faces(self, u=0, v=None):
        if v is None: v=len(self.p)-1
        allowed={i for i in self.up[u] if v in self.up[i]}
        levels=[[()]]
        def visit(c):
            nxt=allowed if not c else allowed & self.up[c[-1]]
            for j in sorted(nxt):
                d=c+(j,)
                if len(levels)<=len(d): levels.append([])
                levels[len(d)].append(d)
                visit(d)
        visit(())
        return levels

def smith_sparse(columns, nrows):
    """SNF via integer unit pivots, then exact Smith form of any residual.

    Every pivot uses integral elementary row/column operations. No matching,
    poset theorem, field rank, or homotopy reduction is used here.
    """
    cols=[dict(c) for c in columns]
    rows=[set() for _ in range(nrows)]
    for j,c in enumerate(cols):
        for i in c: rows[i].add(j)
    versions=[0]*nrows
    heap=[(len(s),i,0) for i,s in enumerate(rows) if s]
    heapq.heapify(heap)
    rank=0
    while heap:
        _,i,version=heapq.heappop(heap)
        if version!=versions[i] or not rows[i]: continue
        units=[j for j in rows[i] if abs(cols[j][i])==1]
        if not units: continue
        j=min(units, key=lambda t:(len(cols[t]),t))
        pivot=cols[j]
        affected=set(pivot)
        for h in list(rows[i]):
            if h==j: continue
            c=cols[h]
            factor=c[i]//pivot[i]
            for r,val in pivot.items():
                old=c.get(r,0); new=old-factor*val
                if new:
                    c[r]=new
                    if not old: rows[r].add(h)
                else:
                    c.pop(r,None); rows[r].discard(h)
                affected.add(r)
        for r in pivot: rows[r].remove(j)
        cols[j]={}
        rank+=1
        for r in affected:
            versions[r]+=1
            if rows[r]: heapq.heappush(heap,(len(rows[r]),r,versions[r]))
        if len(heap)>max(10000,8*nrows):
            heap=[(len(s),r,versions[r]) for r,s in enumerate(rows) if s]
            heapq.heapify(heap)
    active_r=[i for i,s in enumerate(rows) if s]
    active_c=[j for j,c in enumerate(cols) if c]
    nonunits=[]
    if active_r:
        from sympy import Matrix, ZZ
        from sympy.matrices.normalforms import smith_normal_form
        M=Matrix([[cols[j].get(i,0) for j in active_c] for i in active_r])
        S=smith_normal_form(M,domain=ZZ)
        for i in range(min(S.shape)):
            d=abs(int(S[i,i]))
            if d:
                rank+=1
                if d>1: nonunits.append(d)
    return rank,nonunits

def homology(levels):
    sizes=[len(x) for x in levels]
    smith=[(0,[])]
    for degree in range(1,len(levels)):
        prev={f:i for i,f in enumerate(levels[degree-1])}
        columns=[]
        for f in levels[degree]:
            c={prev[f[:j]+f[j+1:]]:(-1)**j for j in range(len(f))}
            columns.append(c)
        # Verify the integral chain condition on every boundary column.
        if degree>=2:
            for f in levels[degree]:
                dd=collections.Counter()
                for j in range(len(f)):
                    g=f[:j]+f[j+1:]
                    for h in range(len(g)):
                        dd[g[:h]+g[h+1:]]+=(-1)**(j+h)
                assert all(v==0 for v in dd.values())
        smith.append(smith_sparse(columns,len(prev)))
    smith.append((0,[]))
    H={}
    for i,n in enumerate(sizes):
        free=n-smith[i][0]-smith[i+1][0]
        torsion=smith[i+1][1]
        assert free>=0
        if free or torsion: H[str(i-1)]={'free':free,'torsion':torsion}
    return H, sizes[1:], [{'rank':r,'nonunits':t} for r,t in smith[1:-1]]

def marked(p):
    return next(b for b in p if b[-1])

def detach(p,w):
    B=marked(p)
    b=list(p); b.remove(B); b.append(w)
    if B!=w: b.append(tuple(x-y for x,y in zip(B,w)))
    return canon(b)

def atom_set(W):
    w=marked(W)
    out=set()
    for b in set(W)-{w}:
        a=list(W); a.remove(w); a.remove(b); a.append(add(w,b))
        out.add(canon(a))
    return out

def mate(W,chain):
    if len(W)==2: return None
    atoms=atom_set(W)
    if chain and chain[0] in atoms:
        rest=mate(chain[0],chain[1:])
        return None if rest is None else (chain[0],)+rest
    w=marked(W)
    pivot=next((detach(p,w) for p in chain if marked(p)!=w),None)
    if pivot is None:
        un=[b for b in W if b!=w]
        total=tuple(sum(b[i] for b in un) for i in range(len(w)))
        pivot=canon([w,total])
    result=list(chain)
    if pivot in result: result.remove(pivot)
    else: result.append(pivot)
    return tuple(sorted(result,key=lambda p:(-len(p),p)))

def check_matching(P,levels):
    faces=[f for level in levels for f in level]
    face_set=set(faces); mates={}; critical=set()
    for f in faces:
        m=mate(P.W,tuple(P.p[i] for i in f))
        if m is None: critical.add(f); continue
        g=tuple(P.index[p] for p in m)
        assert g in face_set and len(set(f)^set(g))==1
        assert mate(P.W,m)==tuple(P.p[i] for i in f)
        mates[f]=g
    un=list(P.W); un.remove(marked(P.W))
    expected=set()
    for word in set(itertools.permutations(un)):
        state=list(P.W); w=marked(P.W); c=[]
        for b in word[:-1]:
            state.remove(w); state.remove(b); w=add(w,b); state.append(w)
            c.append(P.index[canon(state)])
        expected.add(tuple(c))
    assert critical==expected
    indeg=dict.fromkeys(faces,0); outgoing={f:[] for f in faces}
    for f in faces:
        for j in range(len(f)):
            g=f[:j]+f[j+1:]
            a,b=(g,f) if mates.get(f)==g else (f,g)
            outgoing[a].append(b); indeg[b]+=1
    queue=collections.deque(f for f in faces if indeg[f]==0)
    visited=0
    while queue:
        f=queue.popleft(); visited+=1
        for g in outgoing[f]:
            indeg[g]-=1
            if not indeg[g]: queue.append(g)
    assert visited==len(faces)
    return {'faces_including_empty':len(faces),'critical':len(critical),'acyclic':True}

def partitions(n,m=None):
    if n==0:
        yield (); return
    if m is None: m=n
    for a in range(min(m,n),1-1,-1):
        for tail in partitions(n-a,a): yield (a,)+tail

def shape_W(shape):
    # Put one simple colour last.
    shape=list(shape); shape.remove(1); shape.append(1)
    return canon(tuple(int(i==j) for i in range(len(shape)))
                 for j,c in enumerate(shape) for _ in range(c))

def predicted(W):
    un=list(W); un.remove(marked(W))
    return math.factorial(len(un))//math.prod(math.factorial(c) for c in collections.Counter(un).values())

def collision_examples():
    base=[(1,0,0),(0,1,0),(1,1,0)]
    pool=base+[(2,0,0),(0,2,0),(2,1,0)]
    extras=[()]+[(p,) for p in pool]
    extras+=list(itertools.combinations_with_replacement(pool,2))[:8]
    extras+=list(itertools.combinations_with_replacement(pool,3))[:12]
    out=[canon(base+list(e)+[(0,0,1)]) for e in extras]
    assert len(set(out))==27
    return out

def run_case(label,W,matching=True):
    start=time.monotonic(); P=Poset(W); levels=P.faces()
    H,f,smith=homology(levels)
    expected={str(len(W)-3):{'free':predicted(W),'torsion':[]}}
    if len(W)==1: expected={'-1':{'free':1,'torsion':[]}}
    assert H==expected,(label,H,expected)
    record={'case':label,'W':W,'elements':len(P.p),'f':f,'H':H,'smith':smith}
    if matching and len(W)>=2: record['matching']=check_matching(P,levels)
    record['seconds']=round(time.monotonic()-start,3)
    print(json.dumps(record),flush=True)
    return record

def run_intervals():
    records=[]
    cases=[('shape'+str(s),shape_W(s)) for n in range(3,7) for s in partitions(n) if 1 in s]
    cases += [('collision'+str(i),W) for i,W in enumerate(collision_examples()[:15])]
    for label,W in cases:
        P=Poset(W); cache={}
        def calc(u,v):
            if (u,v) not in cache: cache[u,v]=homology(P.faces(u,v))[0]
            return cache[u,v]
        eligible=[]
        for u in range(len(P.p)):
            for v in sorted(P.up[u]):
                if v==len(P.p)-1 or len(P.p[u])-len(P.p[v])<2: continue
                if marked(P.p[u])==marked(P.p[v]): continue
                eligible.append((u,v))
        # An exhaustive small range, followed by a spread of larger examples.
        selected=eligible if len(W)<=5 else eligible[::max(1,len(eligible)//15)][:15]
        for u,v in selected:
            atoms=[a for a in P.covers[u] if (a==v or v in P.up[a]) and marked(P.p[a])!=marked(P.p[u])]
            lhs=calc(u,v); rhs={}
            for a in atoms:
                for dim,h in calc(a,v).items():
                    out=rhs.setdefault(str(int(dim)+1),{'free':0,'torsion':[]})
                    out['free']+=h['free']; out['torsion']+=h['torsion']
            for h in rhs.values(): h['torsion'].sort()
            assert lhs==rhs,(label,u,v,lhs,rhs)
            w=marked(P.p[u]); q=P.index[detach(P.p[v],w)]
            assert q!=u and q!=v and q in P.up[u] and v in P.up[q]
            D=(P.up[u]&{z for z in range(len(P.p)) if v in P.up[z]})-set(atoms)
            for y in D:
                d=P.index[detach(P.p[y],w)]
                assert d in D and (d==q or q in P.up[d])
            records.append({'case':label,'u':P.p[u],'v':P.p[v],'atoms':len(atoms),'H':lhs})
        print(json.dumps({'interval_case':label,'eligible':len(eligible),'checked':len(selected)}),flush=True)
    (ROOT/'intervals.json').write_text(json.dumps(records,indent=2))
    print(json.dumps({'intervals_checked':len(records)}),flush=True)

if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='shapes':
        results=[run_case(str(s),shape_W(s),n<=6) for n in range(1,8) for s in partitions(n) if 1 in s]
        (ROOT/'shapes.json').write_text(json.dumps(results,indent=2))
    elif mode=='collisions':
        results=[run_case('C'+str(i+1),W,len(W)<=6) for i,W in enumerate(collision_examples())]
        (ROOT/'collisions.json').write_text(json.dumps(results,indent=2))
    elif mode=='intervals': run_intervals()
    elif mode=='44':
        W=canon([(1,0)]*4+[(0,1)]*4); P=Poset(W)
        H,f,smith=homology(P.faces())
        result={'shape':[4,4],'elements':len(P.p),'f':f,'H':H,'smith':smith}
        (ROOT/'44.json').write_text(json.dumps(result,indent=2)); print(json.dumps(result),flush=True)
