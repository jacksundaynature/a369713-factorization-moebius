"""Replay the finite certificates and independently check each recorded forest edge."""
import sys,os,json,time,signal,resource
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair,Poset,isomorphism,partitions,sub,contained
from relations import decorated,normal_form
from rank4_enum import signature
from rank4_classify import freeze,splits,diagram
from collections import Counter,defaultdict
from itertools import combinations,product

# This tests gluing directly from Definition 1.2, rather than inferring it
# from the decorated-graph equivalence of Theorem 9.17.
def direct_gluing(p,q):
    a=decorated(p);b=decorated(q);mp=isomorphism(a,b)
    assert mp is not None
    qby={q.evaluate((h,)):h for h in q.groups}
    ix={z:i for i,z in enumerate(p.poset().nodes)}
    phi={g:qby[b.nodes[mp[ix[p.evaluate((g,))]]]] for g in p.groups}
    assert len(set(phi.values()))==len(q.groups)
    def pf(f):return tuple(sorted(phi[g] for g in f))
    assert {pf(r) for r in p.realizations}==set(q.realizations)
    # The families which pack into an individual group are precisely its
    # partitions/refinements with singleton groups discarded.
    for g in p.groups:
        below={tuple(sorted(h for h in part if len(h)>1)) for part in partitions(g)}
        h=phi[g]
        target={tuple(sorted(u for u in part if len(u)>1)) for part in partitions(h)}
        assert {pf(f) for f in below}==target
    assert {pf(f) for f in p.families()}==q.families()
    forward={};back={}
    for f in p.families():
        x=p.evaluate(f);y=q.evaluate(pf(f))
        assert forward.setdefault(x,y)==y
        assert back.setdefault(y,x)==x
    return phi

def main():
    t=time.monotonic();data=json.load(open('rank4-census.json'));ps=[Pair(r['w'],r['y']) for r in data['records']];counts=Counter()
    for p,r in zip(ps,data['records']):
        assert signature(p)==freeze(r['key'])
        fibres=defaultdict(list)
        for f in p.families():
            left=list(p.w)
            for g in f:
                for v in g:left.remove(v)
            z=tuple(sorted(left+[sum(g) for g in f]))
            assert p.evaluate(f)==z
            fibres[z].append(f)
        assert len(fibres)==len(p.poset().nodes)
        for z,fs in fibres.items():
            rank=len(p.w)-len(z)
            if rank<=2:assert len(fs)==1
            if rank==3:assert len(fs)<=2
        counts['records']+=1
    # Every component must lie in one actual isomorphism class.
    comps={}
    for r in data['records']:assert comps.setdefault(r['component'],r['iso'])==r['iso']
    factors=[Pair(r['w'],r['y']) for r in data['factors']]
    for i,j,kind,extra in data['edges']:
        p,q=ps[i],ps[j]
        if kind=='i':direct_gluing(p,q)
        elif kind=='iv-i-iv':
            a=normal_form(p);b=normal_form(q)
            assert len(p.families())==len(p.poset().nodes)
            assert len(q.families())==len(q.poset().nodes)
            assert isomorphism(p.poset(),a.poset()) is not None
            assert isomorphism(q.poset(),b.poset()) is not None
            direct_gluing(a,b)
        elif kind=='ii':
            g=tuple(extra);assert all(p.conditions(g));repl=p.replace(g)
            assert signature(repl)==signature(q)
            direct_gluing(repl,q)
        elif kind=='iii-rank3-iii':
            for p0 in (p,q):
                assert any((isomorphism(a.poset(),factors[extra[0]].poset()) is not None and isomorphism(b.poset(),factors[extra[1]].poset()) is not None) or (isomorphism(b.poset(),factors[extra[0]].poset()) is not None and isomorphism(a.poset(),factors[extra[1]].poset()) is not None) for a,b in splits(p0))
        else:raise AssertionError(kind)
        assert isomorphism(p.poset(),q.poset()) is not None
        counts['edges_'+kind]+=1
    # Recheck a map from every vertex to a representative of its reported
    # undecorated class, including isolated vertices.
    reps={}
    for p,r in zip(ps,data['records']):
        c=r['iso']
        if c in reps:assert isomorphism(p.poset(),reps[c].poset()) is not None
        else:reps[c]=p
    out=dict(counts=dict(counts),iso_classes=len(reps),components=len(comps),unresolved=len(data['unresolved']),elapsed=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open('rank4-audit.json','w') as f:json.dump(out,f)
    print('AUDIT_PASS',json.dumps(out),flush=True)
if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    main()
