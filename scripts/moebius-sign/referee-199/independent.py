import collections, functools, itertools, json, math, pathlib
ROOT=pathlib.Path(__file__).resolve().parent

@functools.lru_cache(None)
def partitions(total):
    blocks=[v for v in itertools.product(*(range(x+1) for x in total)) if any(v)]
    ans=[]
    def rec(rem,k,p):
        if not any(rem):
            ans.append(tuple(p));return
        for i in range(k,len(blocks)):
            v=blocks[i]
            if all(x<=y for x,y in zip(v,rem)):
                rec(tuple(y-x for x,y in zip(v,rem)),i,p+[v])
    rec(total,0,[])
    return tuple(ans)

@functools.lru_cache(None)
def refinements(q):
    result={()}
    for block in q:
        result={tuple(sorted(p+r)) for p in result for r in partitions(block)}
    return frozenset(result)

@functools.lru_cache(None)
def packing(p,q):
    if len(p)<len(q): return False
    if len(p)==len(q): return p==q
    source=tuple(sorted(p,key=lambda v:(-sum(v),v)))
    @functools.lru_cache(None)
    def place(i,slots):
        if i==len(source):return not slots
        block=source[i]
        last=None
        for j,slot in enumerate(slots):
            if slot==last:continue
            last=slot
            if all(x<=y for x,y in zip(block,slot)):
                rest=tuple(y-x for x,y in zip(block,slot))
                nxt=slots[:j]+slots[j+1:]+((rest,) if any(rest) else ())
                if place(i+1,tuple(sorted(nxt))):return True
        return False
    return place(0,tuple(sorted(q)))

def poset(shape):
    ps=sorted(partitions(shape),key=lambda p:(-len(p),p));index={p:i for i,p in enumerate(ps)}
    down=[sorted(index[p] for p in refinements(q) if p!=q) for q in ps]
    mu={}
    for v in range(len(ps)):
        col={v:1}
        for u in reversed(down[v]):
            col[u]=-sum(col[w] for w in col if ps[u] in refinements(ps[w]))
        for u,x in col.items():mu[u,v]=x
    return ps,index,down,mu

def pointed():
    rows=[]
    for shape in [(2,2,1),(3,2,1),(4,1),(3,3,1),(2,2,1,1),(5,1,1)]:
        ps,idx,down,mu=poset(shape);counts=[0,0,0,0]
        raw=(ROOT/('dump_'+'_'.join(map(str,shape))+'.json.tsv')).read_text().splitlines()
        split=raw.index('MU');cpp={int(s.split('\t')[0]):tuple(sorted(map(tuple,json.loads(s.split('\t')[1])))) for s in raw[:split]}
        for s in raw[split+1:]:
            u,v,m=map(int,s.split());assert mu[idx[cpp[u]],idx[cpp[v]]]==m
        for mark,mult in enumerate(shape):
            if mult!=1:continue
            marked=lambda q:next(b for b in q if b[mark])
            for (u,v),m in mu.items():
                if u==v:continue
                assert packing(ps[u],ps[v])
                if len(ps[u])-len(ps[v])<2 or marked(ps[u])==marked(ps[v]):continue
                b=marked(ps[u]);rest=list(ps[u]);rest.remove(b);atoms=set()
                for c in set(rest):
                    rem=rest.copy();rem.remove(c);rem.append(tuple(x+y for x,y in zip(b,c)))
                    a=tuple(sorted(rem))
                    if a in refinements(ps[v]):atoms.add(idx[a])
                assert atoms and m==-sum(mu[a,v] for a in atoms)
                counts[0]+=1
            for v,q in enumerate(ps):
                b=marked(q);t=sum(b)-1;rest=list(q);rest.remove(b)
                rest=tuple(sorted(tuple(x for j,x in enumerate(c) if j!=mark) for c in rest))
                subshape=tuple(shape[j]-b[j] for j in range(len(shape)) if j!=mark)
                small=sorted(refinements(rest),key=lambda p:(-len(p),p));low={}
                for p in small:low[p]=(1 if p==small[0] else -sum(m for z,m in low.items() if z in refinements(p)))
                coef=math.factorial(t)//math.prod(math.factorial(x) for j,x in enumerate(b) if j!=mark)
                assert mu[0,v]==(-1)**t*coef*low[rest]
                counts[1]+=1
            for u,q in enumerate(ps):
                rest=list(q);rest.remove(marked(q));counts_m=collections.Counter(rest)
                predicted=(-1)**(len(q)-1)*math.factorial(len(q)-1)//math.prod(math.factorial(x) for x in counts_m.values())
                assert mu[u,len(ps)-1]==predicted
                counts[2]+=1
            counts[3]+=1
        rows.append(dict(shape=shape,elements=len(ps),intervals=sum(map(len,down)),formula2=counts[0],formula4=counts[1],formula6=counts[2],markers=counts[3]))
        print(rows[-1],flush=True)
    (ROOT/'pointed_results.json').write_text(json.dumps(rows,indent=2))

def witness(u,v):
    u=tuple(sorted(u));v=tuple(sorted(v))
    ps=sorted((p for p in refinements(v) if packing(u,p)),key=lambda p:(-len(p),p))
    assert ps[0]==u and ps[-1]==v
    ms=[];rank=collections.Counter();sums=collections.Counter()
    for j,p in enumerate(ps):
        m=1 if j==0 else -sum(ms[i] for i in range(j) if ms[i] and packing(ps[i],p))
        ms.append(m);r=len(u)-len(p);rank[r]+=1;sums[r]+=m
    return dict(elements=len(ps),mu=ms[-1],rank=len(u)-len(v),rank_counts=dict(rank),rank_sums=dict(sums))

if __name__=='__main__':pointed()
