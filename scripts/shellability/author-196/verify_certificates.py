"""Independent certificate checker: exhaustive vector enumeration and packing.

Does not import the search or build order by binary merges.
Positive certificates are checked against both RAO axioms literally.
Negative certificates are checked as finite inductive rejection proofs.
"""
from functools import lru_cache
from itertools import product
import glob, json, sys, time


@lru_cache(None)
def partitions(total):
    vectors=[v for v in product(*(range(a+1) for a in total)) if any(v)]
    out=[]
    def rec(left,start,acc):
        if not any(left):
            out.append(tuple(acc));return
        for i in range(start,len(vectors)):
            v=vectors[i]
            if all(a<=b for a,b in zip(v,left)):
                rec(tuple(b-a for a,b in zip(v,left)),i,acc+[v])
    rec(total,0,[])
    return frozenset(out)


@lru_cache(None)
def refines(p,q):
    # Place each source occurrence into a target bin. Equal bins are symmetric.
    if len(p)<len(q):return False
    if p==q:return True
    if len(p)==len(q):return False
    if not p:return not q
    block=p[-1]
    for b in set(q):
        if all(x<=y for x,y in zip(block,b)):
            rest=tuple(y-x for x,y in zip(block,b))
            bins=list(q);bins.remove(b)
            if any(rest):bins.append(rest)
            if refines(p[:-1],tuple(sorted(bins))):return True
    return False


def check(path):
    start=time.monotonic();data=json.load(open(path))
    p=[tuple(map(tuple,v)) for v in data['partitions']]
    assert len(p)==len(set(p)) and set(p)==partitions(tuple(data['shape']))
    n=len(p)
    if data['dual']:
        le=lambda i,j:refines(p[j],p[i])
    else:
        le=lambda i,j:refines(p[i],p[j])
    up=[{j for j in range(n) if le(i,j)} for i in range(n)]
    covers=[{j for j in up[i] if abs(len(p[i])-len(p[j]))==1} for i in range(n)]
    assert len(up[0])==n and up[n-1]=={n-1}
    if data['status']=='yes':
        records={(r['x'],frozenset(r['first'])):r['order'] for r in data['certificate']}
        assert (0,frozenset()) in records
        for (x,first),order in records.items():
            assert len(order)==len(covers[x]) and set(order)==covers[x]
            assert set(order[:len(first)])==first
            earlier=[]
            for a in order:
                old={z for z in covers[a] if any(z in up[b] for b in earlier)}
                assert (a,frozenset(old)) in records
                for b in earlier:
                    for y in up[a]&up[b]:
                        assert any(z in up[b0] and y in up[z]
                                   for b0 in earlier for z in covers[a])
                earlier.append(a)
        count=len(records)
    elif data['status']=='no':
        records={(r['x'],frozenset(r['first'])):
                 {frozenset(s) for s in r['dead_prefixes']}
                 for r in data['negative_certificate']}
        root=data.get('negative_root',0)
        assert (root,frozenset()) in records
        for (x,first),dead in records.items():
            assert first<=covers[x] and frozenset() in dead
            assert frozenset(covers[x]) not in dead
            for earlier in dead:
                assert earlier<=covers[x]
                eligible=(first-earlier) or (covers[x]-earlier)
                for a in eligible:
                    old={z for z in covers[a] if any(z in up[b] for b in earlier)}
                    r2=all(any(y in up[z] for z in old)
                           for b in earlier for y in up[a]&up[b])
                    if not r2:continue
                    if (a,frozenset(old)) in records:continue
                    assert earlier|{a} in dead,(path,x,first,earlier,a)
        count=len(records)
    else:raise ValueError('Not a decision certificate')
    out={'file':path,'status':'PASS','claim':data['status'],'dual':data['dual'],
         'elements':n,'strict_intervals':sum(len(v)-1 for v in up),
         'records':count,'seconds':time.monotonic()-start}
    print(json.dumps(out),flush=True)
    return out


if __name__=='__main__':
    paths=sys.argv[1:] or sorted(glob.glob('rao_*.json'))
    results=[]
    for path in paths:
        data=json.load(open(path))
        if data['status'] in ('yes','no'):results.append(check(path))
    json.dump(results,open('certificate_verification.json','w'),indent=2)
