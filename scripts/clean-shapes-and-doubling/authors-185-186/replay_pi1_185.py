"""Independent replay: labelled partitions, packing order, beat and pi1 witnesses."""
import json,time
from validate185 import labelled_elements,grouping_leq


def replay(shape):
    start=time.monotonic()
    cert=json.load(open('pi1_'+'_'.join(map(str,shape))+'.json'))
    E=sorted(labelled_elements(shape),key=lambda x:(-len(x),x))
    N=len(E)
    down=[0]*N
    up=[0]*N
    checks=0
    for i,x in enumerate(E):
        for j in range(i+1,N):
            if len(x)<=len(E[j]):
                continue
            checks+=1
            if grouping_leq(x,E[j]):
                down[j]|=1<<i
                up[i]|=1<<j
    active=set(range(1,N-1))
    def mask(vertices):
        return sum(1<<x for x in vertices)
    for x,w in cert['beat_deletions']:
        assert x in active and w in active
        m=mask(active)
        lo,hi=down[x]&m,up[x]&m
        assert ((lo&(1<<w) and lo&~(down[w]|1<<w)==0) or
                (hi&(1<<w) and hi&~(up[w]|1<<w)==0))
        active.remove(x)
    assert active==set(cert['vertices'])
    edges=[tuple(e) for e in cert['edges']]
    actual={(x,y) for x in active for y in active if down[y]&(1<<x)}
    assert set(edges)==actual and len(edges)==len(actual)
    parent={v:v for v in active}
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    dead=set()
    for i in cert['tree']:
        assert i not in dead
        x,y=edges[i]
        assert root(x)!=root(y)
        parent[root(x)]=root(y)
        dead.add(i)
    assert len(dead)==len(active)-1
    for e,t in cert['proof']:
        tri=cert['triangles'][t]
        assert len(set(tri))==3 and e in tri and e not in dead
        pairs={edges[j] for j in tri}
        verts=sorted({v for pair in pairs for v in pair})
        assert len(verts)==3
        a,b,c=verts
        assert pairs=={(a,b),(a,c),(b,c)}
        assert all(j in dead for j in tri if j!=e)
        dead.add(e)
    assert len(dead)==len(edges)
    return dict(shape=shape,poset_size=N,packing_order_tests=checks,verified_triangle_relations=len(cert['proof']),
                all_generators_trivial=True,seconds=time.monotonic()-start)


if __name__=='__main__':
    out=[]
    for shape in [(2,2,2),(3,2,2),(3,3,2),(3,3,3)]:
        r=replay(shape)
        out.append(r)
        print(json.dumps(r),flush=True)
    json.dump(out,open('pi1_replay185.json','w'),indent=2)
