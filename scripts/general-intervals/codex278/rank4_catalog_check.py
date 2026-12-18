"""Reconstruct every unbounded-census witness using labeled occurrences."""
import sys,os,json,time,signal,resource
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair
from rank4_crosscheck import labeled,class_families,forbidden
from itertools import product
from collections import defaultdict,Counter

def main():
    start=time.monotonic();data=json.load(open('rank4-census.json'));counts=Counter()
    pats={n:[pat for pat in labeled(n) if len(pat)==n-4 and all(len(g)>1 for g in pat)] for n in range(5,9)}
    for rec in data['records']:
        w=tuple(rec['w']);y=tuple(rec['y']);p=Pair(w,y);rr=set()
        for pat in pats[len(w)]:
            r=tuple(sorted(tuple(w[i] for i in g) for g in pat))
            if tuple(sorted(map(sum,r)))==y:rr.add(r)
        assert rr==set(p.realizations)
        assert not set(w).intersection(y)
        assert not any(forbidden(c,w) for r in rr for c in r)
        fs=set()
        for r in rr:
            for parts in product(*(class_families(c) for c in r)):
                fs.add(tuple(sorted(g for f in parts for g in f)))
        assert fs==p.families()
        q={}
        for f in fs:
            left=list(w)
            for g in f:
                for v in g:left.remove(v)
            q[f]=tuple(sorted(left+[sum(g) for g in f]))
            assert q[f]==p.evaluate(f)
        pos=p.poset();assert set(q.values())==set(pos.nodes)
        covers=set()
        for f in fs:
            for j,c in enumerate(f):
                for part in labeled(len(c)):
                    if len(part)!=2:continue
                    h=tuple(sorted(f[:j]+f[j+1:]+tuple(tuple(c[i] for i in b) for b in part if len(b)>1)))
                    assert h in fs
                    covers.add((q[h],q[f]))
        assert covers=={(pos.nodes[i],pos.nodes[j]) for j,ds in enumerate(pos.down) for i in ds}
        counts['records']+=1;counts['families']+=len(fs);counts['poset_elements']+=len(pos.nodes);counts['cover_relations']+=len(covers)
    out=dict(counts=dict(counts),elapsed=round(time.monotonic()-start,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open('rank4-catalog-check.json','w') as f:json.dump(out,f)
    print('CATALOG_CHECK_PASS',json.dumps(out),flush=True)
if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    main()
