"""Cross-checks and finite simple-connectivity certificates."""
import collections
import itertools
import json
import random
import time
from homology185 import *


def labelled_elements(shape):
    colors = [i for i,m in enumerate(shape) for _ in range(m)]
    blocks=[]
    result=set()
    def rec(t):
        if t==len(colors):
            result.add(tuple(sorted(tuple(sum(colors[x]==i for x in b) for i in range(len(shape))) for b in blocks)))
            return
        for b in blocks:
            b.append(t)
            rec(t+1)
            b.pop()
        blocks.append([t])
        rec(t+1)
        blocks.pop()
    rec(0)
    return result


def grouping_leq(x,y):
    bins=list(y)
    def rec(i):
        if i==len(x):
            return all(not any(b) for b in bins)
        tried=set()
        for j,b in enumerate(bins):
            if b in tried:
                continue
            tried.add(b)
            if all(u<=v for u,v in zip(x[i],b)):
                bins[j]=tuple(v-u for u,v in zip(x[i],b))
                if rec(i+1):
                    return True
                bins[j]=b
        return False
    return rec(0)


def pi1_certificate(shape):
    """Collapse a spanning tree, then kill edges using triangle relations.

    Each new trivial edge is proved trivial from two already trivial edges.
    This is a sufficient criterion, not a general fundamental-group solver.
    """
    E,L,U=make_poset(shape)
    vertices,beats=beat_core(L,U)
    vmask=sum(1<<x for x in vertices)
    edges=[(x,y) for y in vertices for x in bits(L[y]&vmask)]
    edgeid={e:i for i,e in enumerate(edges)}
    parent={x:x for x in vertices}
    def root(x):
        while parent[x]!=x:
            x=parent[x]
        return x
    dead=set()
    tree=[]
    for i,(x,y) in enumerate(edges):
        a,b=root(x),root(y)
        if a!=b:
            parent[a]=b
            dead.add(i)
            tree.append(i)
    assert len(tree)==len(vertices)-1
    triangles=[]
    for z in vertices:
        for y in bits(L[z]&vmask):
            for x in bits(L[y]&vmask):
                triangles.append((edgeid[x,y],edgeid[y,z],edgeid[x,z]))
    byedge=[[] for _ in edges]
    for t,tri in enumerate(triangles):
        for e in tri:
            byedge[e].append(t)
    queue=collections.deque(range(len(triangles)))
    proof=[]
    while queue:
        t=queue.popleft()
        unknown=[e for e in triangles[t] if e not in dead]
        if len(unknown)==1:
            e=unknown[0]
            dead.add(e)
            proof.append((e,t))
            queue.extend(byedge[e])
    cert=dict(shape=shape,vertices=vertices,beat_deletions=beats,edges=edges,tree=tree,
              triangles=triangles,proof=proof,remaining=len(edges)-len(dead))
    # Replay using only the supplied witness list.
    check=set(tree)
    for e,t in proof:
        assert e not in check and e in triangles[t]
        assert all(f in check for f in triangles[t] if f!=e)
        check.add(e)
    assert len(check)==len(dead)
    with open('pi1_'+ '_'.join(map(str,shape))+'.json','w') as f:
        json.dump(cert,f,separators=(',',':'))
    return dict(shape=shape,core=len(vertices),edges=len(edges),triangles=len(triangles),
                tree=len(tree),triangle_steps=len(proof),remaining=len(edges)-len(dead))


def tests():
    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    rng=random.Random(185)
    for _ in range(300):
        m,n=rng.randrange(1,9),rng.randrange(1,9)
        A=[[rng.randrange(-4,5) for j in range(n)] for i in range(m)]
        C=Chain()
        rows=[C.add(0,0,{}) for i in range(m)]
        for j in range(n):
            C.add(1,0,{rows[i]:A[i][j] for i in range(m) if A[i][j]})
        h,_=C.homology()
        S=smith_normal_form(Matrix(A),domain=ZZ)
        ds=[abs(int(S[i,i])) for i in range(min(m,n)) if S[i,i]]
        expected={}
        for k,rank,ts in [(0,m-len(ds),[x for x in ds if x>1]),(1,n-len(ds),[])]:
            if rank or ts:
                expected[k]=dict(rank=rank,torsion=ts)
        assert h==expected,(A,h,expected)
    checks=0
    shapes=[]
    for n in range(2,8):
        for s in partitions(n):
            E,L,U=make_poset(s)
            assert set(E)==labelled_elements(s)
            if n<=6:
                for i,x in enumerate(E):
                    for j,y in enumerate(E):
                        assert grouping_leq(x,y)==(i==j or bool(L[j]&(1<<i)))
                        checks+=1
            F,_=filtered_complex(E,L,check_each=True)
            D,fvec=direct_complex(list(range(1,len(E)-1)),L)
            assert F.homology()[0]==D.homology()[0]
            shapes.append(s)
    result=dict(random_integer_matrices=300,shapes=shapes,pair_checks=checks,
                exact_direct_comparisons=len(shapes))
    print(json.dumps(result),flush=True)
    with open('validation185.json','w') as f:
        json.dump(result,f,indent=2)


if __name__=='__main__':
    import sys
    if '--pi1' in sys.argv:
        results=[pi1_certificate(s) for s in [(2,2,2),(3,2,2),(3,3,2),(3,3,3)]]
        print(json.dumps(results,indent=2))
        with open('pi1_summary185.json','w') as f:
            json.dump(results,f,indent=2)
    else:
        tests()
