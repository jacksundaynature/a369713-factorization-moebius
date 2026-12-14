from graph195 import *

def joinpart(parts,universe):
    groups=[set([i]) for i in universe]
    for p in parts:
        for B in p:
            touched=[g for g in groups if g&set(B)]
            groups=[g for g in groups if not g&set(B)]+[set().union(*touched)]
    return tuple(sorted(tuple(sorted(g)) for g in groups))

def audit(m):
    Q=Poset((2,)*m); endpoints=fibres_count=jtop=0
    for vi,v in enumerate(Q.p):
        if any(max(b)>1 for b in v):continue
        endpoints+=1
        supports=[tuple(i for i,a in enumerate(b) if a) for b in v]
        factors=[tuple(tuple(sorted(tuple(S[i] for i in bits(B)) for B in p)) for p in setparts(len(S))) for S in supports]
        states=list(it.product(*factors)); lifts=defaultdict(list)
        for p in states:
            q=tuple(sorted(tuple(int(i in B) for i in range(m)) for pp in p for B in pp))
            lifts[q].append(p)
        assert set(lifts)=={Q.p[i] for i in bits(Q.down[vi]|(1<<vi))}
        top=tuple((S,) for S in supports)
        # Components of the graph whose vertices are upper block occurrences.
        comps=[sorted(c) for c,e in components(v)]
        for z,F in lifts.items():
            if z==Q.p[0] or z==v:continue
            fibres_count+=1
            J=tuple(joinpart([p[i] for p in F],supports[i]) for i in range(len(v)))
            if J!=top:continue
            jtop+=1; local=[]; k=0
            for C in comps:
                options=set(tuple(p[i] for i in C) for p in F)
                if len(C)>=3:
                    assert options=={tuple(top[i] for i in C)}
                else:
                    assert len(C)==2
                    assert len(options) in (1,2)
                    if len(options)==1:assert options=={tuple(top[i] for i in C)}
                    else:
                        a,b=sorted(options); assert a==tuple(reversed(b))
                        assert all(joinpart([a[j],b[j]],supports[i])==top[i] for j,i in enumerate(C))
                        k+=1
                local.append(options)
            assert k>=1 and len(F)==2**k
            assert len(F)==__import__('math').prod(len(x) for x in local)
    return {'m':m,'squarefree_endpoints':endpoints,'proper_fibres':fibres_count,'join_top_fibres':jtop}

rows=[audit(m) for m in (2,3,4)]
(ROOT/'squarefree_results.json').write_text(json.dumps(rows,indent=2));print(rows)
