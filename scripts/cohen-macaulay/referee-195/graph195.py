"""Exhaustive labelled grouping and bipartite-switch tests from set partitions."""
from audit195 import *
from collections import defaultdict

@functools.lru_cache(None)
def setparts(n):
    if n==0: return ((),)
    out=[]
    for p in setparts(n-1):
        out.append(p+(1<<(n-1),))
        for i in range(len(p)):
            out.append(p[:i]+(p[i]|(1<<(n-1)),)+p[i+1:])
    return tuple(out)

def components(W):
    n=len(W); adj=[set() for _ in W]; fixed=set()
    for j in range(len(W[0])):
        occ=[i for i,w in enumerate(W) for _ in range(w[j])]
        if len(occ)==1 or len(occ)==2 and occ[0]==occ[1]: fixed.update(occ)
        if len(occ)==2 and occ[0]!=occ[1]:
            a,b=occ; adj[a].add(b);adj[b].add(a)
    unseen=set(range(n)); out=[]
    while unseen:
        root=min(unseen); col={root:0}; stack=[root]; bip=True
        while stack:
            x=stack.pop(); unseen.discard(x)
            for y in adj[x]:
                if y not in col: col[y]=1-col[x];stack.append(y)
                elif col[y]==col[x]: bip=False
        out.append((col, bip and not (fixed&set(col))))
    return out

def fibres(W):
    out=defaultdict(lambda: {'assignments':set(),'partitions':[]})
    for pi in setparts(len(W)):
        sums=[tuple(sum(W[i][c] for i in bits(B)) for c in range(len(W[0]))) for B in pi]
        target=tuple(sorted(sums)); info=out[target];info['partitions'].append(pi)
        choices=[]
        for val in sorted(set(target)):
            src=[j for j,b in enumerate(sums) if b==val]
            dst=[j for j,b in enumerate(target) if b==val]
            choices.append([list(zip(src,perm)) for perm in it.permutations(dst)])
        for combo in it.product(*choices):
            a=[0]*len(W)
            for pairing in combo:
                for src,dst in pairing:
                    for i in bits(pi[src]):a[i]=dst
            info['assignments'].add(tuple(a))
    return out

def audit(shape):
    P=Poset(shape); count=assignments=pair_tests=nontriv=multi=0
    for ui,W in enumerate(P.p):
        comps=components(W); fs=fibres(W)
        assert set(fs)=={P.p[v] for v in bits(P.up[ui]|(1<<ui))}
        for v,info in fs.items():
            count+=1; actual=info['assignments']; assignments+=len(actual)
            pair_tests+=len(actual)**2
            f=min(actual); switches=[]
            for col,eligible in comps:
                if not eligible:continue
                vals=[{f[i] for i,c in col.items() if c==j} for j in (0,1)]
                if all(len(t)==1 for t in vals) and vals[0]!=vals[1]:switches.append(col)
            predicted=set()
            for choose in range(1<<len(switches)):
                g=list(f)
                for k,col in enumerate(switches):
                    if choose>>k&1:
                        vals={c:f[i] for i,c in col.items()}
                        for i,c in col.items():g[i]=vals[1-c]
                predicted.add(tuple(g))
            assert actual==predicted,(W,v,actual,predicted)
            # Check the unique equal-vector orbit / nontrivial meet alternative.
            types={w:i for i,w in enumerate(sorted(set(W)))}
            orbits=set()
            for pi in info['partitions']:
                orbits.add(tuple(sorted(tuple(sorted(types[W[i]] for i in bits(B))) for B in pi)))
            if len(orbits)>1:
                multi+=1
                meet=list(info['partitions'][0])
                for pi in info['partitions'][1:]:meet=[a&b for a in meet for b in pi if a&b]
                assert any(B&(B-1) for B in meet),(W,v)
                nontriv+=1
        if ui%200==0:print('graph progress',shape,ui,P.n,flush=True)
    result={'shape':shape,'elements':P.n,'weak_intervals':count,'assignments':assignments,
            'ordered_assignment_pairs_covered':pair_tests,'multiple_type_fibres':multi,'nontrivial_meets':nontriv}
    print(result,flush=True); return result

if __name__=='__main__':
    rows=[audit(s) for s in [(2,),(2,2),(2,2,2),(2,2,2,2),(2,2,1),(2,2,2,1)]]
    (ROOT/'graph_results.json').write_text(json.dumps(rows,indent=2))
