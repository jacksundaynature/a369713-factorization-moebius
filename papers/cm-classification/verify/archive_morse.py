"""Augmented clique-complex homology via an explicit acyclic vertex matching.

At a node, match all faces avoiding non-neighbours of a pivot by toggling
that pivot. Partition the other faces by their first non-neighbour present.
Along a gradient path these branch indices can only increase. Recursing
inside each branch therefore gives an acyclic matching. Every cancelled
incidence is a unit. Projection follows the boundary relation of its pair.
"""
from archive_integral import *
sys.setrecursionlimit(10000)

def morse_homology(P,mask,dominated=False):
    mask=P.reduce(mask)
    nodes={}; lookup={}
    def node(A):
        if A in nodes:return nodes[A]
        original=A; deleted=[]
        if dominated:
            while True:
                degrees={x:bin(P.adj[x]&A).count('1') for x in bits(A)}
                if max(degrees.values())==len(degrees):break
                found=False
                for x in sorted(degrees,key=degrees.get):
                    nx=P.adj[x]&A
                    for y in bits(nx & ~(1<<x)):
                        if degrees[y]>=degrees[x] and nx & ~P.adj[y]==0:
                            deleted.append((x,y));A^=1<<x;found=True;break
                    if found:break
                if not found:break
        # Few branches minimize the matching tree.
        v=min(bits(A),key=lambda v:bin(A & ~P.adj[v]).count('1'))
        non=A & ~P.adj[v]; nodes[original]=(v,non,deleted,A);return nodes[original]
    critical=[]
    def enumerate_critical(A,S):
        if not A:
            critical.append(S)
            if len(critical)%10000==0:memory_check()
            return
        v,non,deleted,A=node(A)
        for w in bits(non):
            below=(1<<(w+1))-1
            child=A & P.adj[w] & ~(non&below) & ~(1<<w)
            enumerate_critical(child,S|(1<<w))
    enumerate_critical(mask,0)
    critset=set(critical)
    def matched(s):
        A=mask; rem=s
        while A:
            v,non,deleted,A=node(A)
            for x,y in deleted:
                if (rem>>x)&1:return y
            chosen=rem&non
            if not chosen:return v
            bit=chosen & -chosen; w=bit.bit_length()-1
            A=A & P.adj[w] & ~(non&((1<<(w+1))-1)) & ~bit
            rem ^= bit
        assert s in critset
        return None
    levels={}
    for s in critical:levels.setdefault(bin(s).count('1')-1,[]).append(s)
    if P.n>1000:print('critical', {d:len(ls) for d,ls in levels.items()},flush=True)
    dimensions=sorted(levels); ranks={}; tors={}; projected=0
    for d in sorted(dimensions,reverse=True):
        if d==-1:ranks[d]=0;tors[d]=[];continue
        @functools.lru_cache(maxsize=100000)
        def project(s):
            nonlocal projected
            if s in critset:return {s:1}
            v=matched(s)
            if (s>>v)&1:return {}
            tau=s|(1<<v); pos=bin(tau&((1<<v)-1)).count('1'); sign=(-1)**pos
            out={}
            for j,w in enumerate(bits(tau)):
                if w==v:continue
                a=-sign*((-1)**j)
                for t,b in project(tau^(1<<w)).items():
                    val=out.get(t,0)+a*b
                    if val:out[t]=val
                    else:out.pop(t,None)
            projected+=1
            if projected%10000==0:memory_check()
            return out
        def cols():
            for s in levels[d]:
                col={}
                for j,w in enumerate(bits(s)):
                    for t,a in project(s^(1<<w)).items():
                        val=col.get(t,0)+((-1)**j)*a
                        if val:col[t]=val
                        else:col.pop(t,None)
                yield col
        ranks[d],tors[d]=smith_stream(cols())
        if P.n>1000:print('degree',d,'rank',ranks[d],'torsion',len(tors[d]),'projected',projected,'rss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
    out={}
    for d,ls in levels.items():
        free=len(ls)-ranks.get(d,0)-ranks.get(d+1,0);ts=tors.get(d+1,[])
        if free or ts:out[str(d)]={'free':free,'torsion':ts}
    return {'groups':out,'euler':sum((-1)**d*len(ls) for d,ls in levels.items()),
            'critical_counts':{str(d):len(ls) for d,ls in levels.items()},'tree_nodes':len(nodes),'projected_faces':projected}

if __name__=='__main__':
    shape=tuple(map(int,sys.argv[1].split(',')));P=Poset(shape)
    u=int(sys.argv[2]) if len(sys.argv)>2 else 0;v=P.n-1
    start=time.monotonic();h=morse_homology(P,P.up[u]&P.down[v],dominated='--dominated' in sys.argv);assert h['euler']==P.mobius(u,v)
    out={'shape':shape,'u':u,'v':v,'homology':h,'seconds':time.monotonic()-start,'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (ROOT/('morse'+''.join(map(str,shape))+'_'+str(u)+'.json')).write_text(json.dumps(out,indent=2));print(json.dumps(out),flush=True)
