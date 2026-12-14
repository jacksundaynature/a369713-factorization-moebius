"""Definition-based finite checks of the graph fibre lemmas for REQ-194.

This does not replace the general proofs. All scratch output stays here.
"""
import sys, itertools, json, time, signal, resource
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-187','../REQ-190']
from topology import Poset, bottom, canon, bits, simplicial_homology
from audit import beat
from a_homology import filtered
from functools import lru_cache
signal.alarm(900)

def setparts(n):
    if n==0:return [()]
    out=[]
    for p in setparts(n-1):
        out.append(p+(1<<(n-1),))
        for j,b in enumerate(p):out.append(p[:j]+(b|(1<<(n-1)),)+p[j+1:])
    return out

def ple(p,q):return all(any(b&c==b for c in q) for b in p)
def meet(ps,n):
    ans=[]
    for x in range(n):
        sig=tuple(next(i for i,b in enumerate(p) if b>>x&1) for p in ps)
        for s,j in ans:
            if s==sig:j.append(x);break
        else:ans.append((sig,[x]))
    return tuple(sorted(sum(1<<x for x in a) for s,a in ans))
def join(ps,n):
    par=list(range(n))
    def root(x):
        while par[x]!=x:x=par[x]
        return x
    for p in ps:
        for b in p:
            vs=list(bits(b))
            for x in vs[1:]:par[root(x)]=root(vs[0])
    ds={}
    for x in range(n):ds[root(x)]=ds.get(root(x),0)|(1<<x)
    return tuple(sorted(ds.values()))

def sums(p,W):
    return canon(tuple(sum(W[j][k] for j in bits(b)) for k in range(len(W[0]))) for b in p)
def abstract(p,W):
    types=sorted(set(W));return canon(tuple(sum(W[j]==w for j in bits(b)) for w in types) for b in p)

def graph_components(W):
    n=len(W); adj=[set() for _ in W]; marked=set()
    for k in range(len(W[0])):
        inds=[j for j,w in enumerate(W) if w[k]]
        if len(inds)==1:marked.add(inds[0])
        else:
            assert len(inds)==2 and all(W[j][k]==1 for j in inds)
            a,b=inds;adj[a].add(b);adj[b].add(a)
    seen=set();out=[]
    for a in range(n):
        if a in seen:continue
        todo=[a];side={a:0};good=True
        for x in todo:
            if x in marked:good=False
            for y in adj[x]:
                if y not in side:side[y]=1-side[x];todo.append(y)
                elif side[y]==side[x]:good=False
        seen.update(todo);out.append((todo,side,good))
    return out

def test_W(W):
    n=len(W);parts=setparts(n);fib={}
    for p in parts:fib.setdefault(sums(p,W),[]).append(p)
    checked=0
    for z,lifts in fib.items():
        if len(z)==n:continue
        orbs={abstract(p,W) for p in lifts}
        M=meet(lifts,n)
        assert len(orbs)==1 or len(M)<n,(W,z,orbs,M)
        # If the meet is nonbottom, all paired initial copies leave it invariant.
        if len(M)<n:
            for i in range(n):
                for j in range(i):
                    if W[i]==W[j]:
                        perm=list(range(n));perm[i],perm[j]=perm[j],perm[i]
                        moved=tuple(sorted(sum(1<<perm[k] for k in bits(b)) for b in M))
                        assert moved==M
        checked+=1
    return checked

def source_product(v):
    supports=[list(bits(b)) for b in v]
    factors=[setparts(len(s)) for s in supports]
    def image(p):return tuple(sorted(sum(1<<s[k] for k in bits(b)) for s,f in zip(supports,p) for b in f))
    ps=list(itertools.product(*factors));fib={}
    for p in ps:fib.setdefault(image(p),[]).append(p)
    return supports,ps,fib

def squarefree_fibres(v):
    ss,ps,fib=source_product(v);t=len(v)
    for z,lifts in fib.items():
        if z==v or all(bin(b).count('1')==1 for b in z):continue
        J=tuple(join([p[j] for p in lifts],len(ss[j])) for j in range(t))
        full=all(len(j)==1 for j in J)
        # For full join, each original top graph component has exactly one
        # component downstairs; all ambiguity lies in isolated parallel bundles.
        W=tuple(tuple(int(b>>k&1) for k in range(max(v).bit_length())) for b in z)
        comps=graph_components(W)
        if full:
            edge_sets=[]
            for vs,_,_ in comps:
                e=0
                for a in vs:e |= z[a]
                edge_sets.append(e)
            assert all(sum(bool(b&e) for e in edge_sets)==1 for b in v),(v,z,J)
            # Orbit of the lifts under swaps of equal top blocks is unique.
            def orbitkey(p):
                groups={}
                for b,q in zip(v,p):groups.setdefault(b,[]).append(q)
                return tuple((b,tuple(sorted(qs))) for b,qs in sorted(groups.items()))
            assert len({orbitkey(p) for p in lifts})==1,(v,z,lifts)
    return len(ps),len(fib)

def run():
    start=time.monotonic();stats={'W_configurations':0,'W_fibres':0,'squarefree_tops':0,'squarefree_source_elements':0,'squarefree_images':0}
    for shape in [(2,2),(2,2,1),(2,2,2),(2,2,2,1),(2,2,2,2)]:
        P=Poset(bottom(shape))
        for W in P.p:
            if len(W)<=7:
                stats['W_configurations']+=1;stats['W_fibres']+=test_W(W)
        print('W',shape,stats,flush=True)
    for m in range(2,5):
        P=Poset(bottom((2,)*m))
        for p in P.p:
            if all(max(w)<=1 for w in p):
                v=tuple(sorted(sum(w[k]<<k for k in range(m)) for w in p))
                a,b=squarefree_fibres(v)
                stats['squarefree_tops']+=1;stats['squarefree_source_elements']+=a;stats['squarefree_images']+=b
        print('SQUAREFREE',m,stats,flush=True)
    stats['seconds']=time.monotonic()-start;stats['peak_rss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    json.dump(stats,open('fibre_verification.json','w'),indent=2);print(json.dumps(stats),flush=True)
if __name__=='__main__':run()
