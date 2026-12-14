"""Construct and check both simple-colour lifts on every small interval."""
import collections
import functools
import json
import time
from independent import Poset, Solver, ROOT, bits, mask


def run(shape):
    start=time.monotonic()
    p=Poset(shape)
    mark=[next(b for b in part if b[-1]) for part in p.nodes]
    counts=collections.Counter()
    smaller={}

    def detach(u,z):
        w=mark[u]
        out=list(p.nodes[z])
        out.remove(mark[z])
        out.append(w)
        residual=tuple(a-b for a,b in zip(mark[z],w))
        assert all(a>=0 for a in residual)
        if any(residual):
            out.append(residual)
        return p.index[tuple(sorted(out))]

    @functools.lru_cache(None)
    def fixed_tree(u,v):
        assert mark[u]==mark[v]
        o=p.interval(u,v)
        solver=Solver(o)
        assert solver.solve() is not None
        def build(x,f):
            seq=solver.memo[x,f]
            used=0
            children=[]
            for a in seq:
                childfirst,_=o.extension(a,used)
                children.append(build(a,childfirst))
                used |= 1 << a
            return (x,tuple(children))
        return build(u,0)

    @functools.lru_cache(None)
    def lift(u,v,base=None,reverse=False):
        if mark[u]==mark[v]:
            return fixed_tree(u,v) if base is None else base
        q=detach(u,v)
        if base is None:
            base=fixed_tree(u,q)
        assert base[0]==u
        unmarked=[child[0] for child in base[1]]
        atoms=list(bits(p.covers[u]&p.down[v]))
        assert set(unmarked)=={a for a in atoms if mark[a]==mark[u]}
        marked=sorted(set(atoms)-set(unmarked),reverse=reverse)
        children=[lift(child[0],v,child,reverse) for child in base[1]]
        children += [lift(a,v,None,reverse) for a in marked]
        return u,tuple(children)

    def check_tree(tree,v):
        @functools.lru_cache(None)
        def check(node,first=0):
            x,children=node
            seq=[child[0] for child in children]
            assert mask(seq)==p.covers[x]&p.down[v] and len(seq)==len(set(seq))
            required=set(bits(first))
            assert set(seq[:len(required)])==required
            for j,child in enumerate(children):
                a=child[0]
                ca=p.covers[a]&p.down[v]
                forced=mask(z for z in bits(ca) if any(p.up[b]>>z&1 for b in seq[:j]))
                for b in seq[:j]:
                    for y in bits(p.up[a]&p.up[b]&p.down[v]):
                        assert any(p.up[z]>>y&1 for z in bits(forced))
                check(child,forced)
        check(tree)
        return check.cache_info().currsize

    def tree_facets(tree,v):
        x,children=tree
        if not children:
            assert x==v
            return [()]
        out=[]
        for child in children:
            a=child[0]
            out.extend((() if a==v else (a,))+tail for tail in tree_facets(child,v))
        return out

    @functools.lru_cache(None)
    def shell(u,v):
        if p.rank[v]-p.rank[u]<=1:
            return ((),)
        if mark[u]==mark[v]:
            return tuple(tree_facets(fixed_tree(u,v),v))
        q=detach(u,v)
        out=[f+(q,) for f in shell(u,q)]
        remaining=[z for z in bits(p.up[u]&p.down[v]) if z not in (u,v) and mark[z]!=mark[u]]
        remaining.sort(key=lambda z:(-p.rank[z],z))
        for z in remaining:
            dz=detach(u,z)
            left=[f+(dz,) for f in shell(u,dz)] if dz!=u else [()]
            right=shell(z,v)
            # Lexicographic product shelling of the two factors, then cone at z.
            out.extend(a+(z,)+b for a in left for b in right)
        return tuple(out)

    def verify_shell(u,v,facets):
        # Direct definition: all old faces in F lie in a previously present ridge.
        old={frozenset()}
        seen=set()
        width=p.rank[v]-p.rank[u]-1
        for j,chain in enumerate(facets):
            assert len(chain)==max(width,0)
            path=(u,)+chain+(v,)
            assert all(p.covers[a]>>b&1 for a,b in zip(path,path[1:]))
            f=frozenset(chain)
            assert f not in seen
            ridges=[f-{a} for a in f if f-{a} in old]
            subfaces=[frozenset()]
            for a in f:
                subfaces += [s|{a} for s in subfaces]
            if j:
                assert ridges
                for s in subfaces:
                    if s in old:
                        assert any(s<=r for r in ridges)
            old.update(subfaces)
            seen.add(f)
        ways={v:1}
        for x in sorted(bits(p.up[u]&p.down[v]),reverse=True):
            if x!=v:
                ways[x]=sum(ways[y] for y in bits(p.covers[x]&p.down[v]))
        assert len(seen)==ways[u]
        return len(seen)

    for u in range(len(p.nodes)):
        for v in bits(p.up[u] & ~(1<<u)):
            counts['intervals']+=1
            fixed=mark[u]==mark[v]
            counts['fixed' if fixed else 'growing']+=1
            inside=p.up[u]&p.down[v]
            if fixed:
                # Occurrence deletion must preserve every comparison, not just size.
                projected={}
                for z in bits(inside):
                    rem=list(p.nodes[z]); rem.remove(mark[u])
                    projected[z]=tuple(tuple(b[:-1]) for b in rem)
                assert len(set(projected.values()))==len(projected)
                nu=tuple(a-b for a,b in zip(shape[:-1],mark[u][:-1]))
                if nu not in smaller:
                    smaller[nu]=Poset(nu)
                s=smaller[nu]
                translate={z:s.index[part] for z,part in projected.items()}
                expected=s.up[translate[u]]&s.down[translate[v]]
                assert set(translate.values())==set(bits(expected))
                for z in bits(inside):
                    assert mark[z]==mark[u]
                    for t in bits(inside):
                        assert bool(p.up[z]>>t&1)==bool(s.up[translate[z]]>>translate[t]&1)
            else:
                q=detach(u,v)
                assert p.rank[q]==p.rank[v]-1
                for z in bits(inside):
                    dz=detach(u,z)
                    assert inside>>dz&1 and p.up[dz]>>z&1
                    assert detach(u,dz)==dz
                    assert (mark[z]==mark[u]) == bool(p.down[q]>>z&1)
                    if z!=u and mark[z]!=mark[u]:
                        assert p.rank[dz]==p.rank[z]-1
                    for t in bits(p.up[z]&p.down[v]):
                        assert p.up[dz]>>detach(u,t)&1
            for reverse in (False,True):
                counts['rao_recursive_checks']+=check_tree(lift(u,v,None,reverse),v)
            nfacets=verify_shell(u,v,shell(u,v))
            counts['shell_facets_across_intervals']+=nfacets
            if u==p.bottom and v==p.top:
                counts['whole_facets']=nfacets
    result={'shape':shape,'elements':len(p.nodes),**counts,'seconds':time.monotonic()-start}
    (ROOT/('pointed_'+'_'.join(map(str,shape))+'.json')).write_text(json.dumps(result,indent=2))
    print(json.dumps(result),flush=True)


if __name__=='__main__':
    for shape in [(2,2,1),(3,2,1),(3,3,1)]:
        run(shape)
