"""Exact, independent shelling replay from the saved facet data."""
import array
import collections
import hashlib
import json
import resource
import sys
import time
from independent import DATA, ROOT, Poset, bits


def verify_file(filename,top_part=None):
    start=time.monotonic()
    p=Poset((3,3,3))
    d=json.loads((DATA/'shell_nodes.json').read_text())
    ps=[tuple(tuple(b) for b in part) for part in d['partitions']]
    assert len(set(ps))==len(p.nodes) and set(ps)==set(p.nodes)
    mapping={i:p.index[part] for i,part in enumerate(ps)}
    decode={}
    for i,(r,local) in enumerate(zip(d['ranks'],d['local'])):
        assert r==p.rank[mapping[i]]
        assert (r,local) not in decode and 0 < local < 256
        decode[r,local]=mapping[i]
    hi=p.top if top_part is None else p.index[top_part]
    width=p.rank[hi]-1
    inside=p.down[hi]
    count=[0]*len(p.nodes)
    count[hi]=1
    for x in reversed(range(hi)):
        if inside >> x & 1:
            count[x]=sum(count[y] for y in bits(p.covers[x]&inside))
    raw=(DATA/filename).read_bytes()
    assert len(raw)%8==0
    codes=array.array('Q')
    codes.frombytes(raw)
    if sys.byteorder!='little':
        codes.byteswap()
    old={0}
    facets=set()
    h=collections.Counter()
    maxmask=(1<<(8*width))-1
    ridgemasks=[maxmask ^ (255<<(8*i)) for i in range(width)]
    for j,code in enumerate(codes):
        assert code & ~maxmask == 0
        assert code not in facets
        chain=[p.bottom]+[decode[i+1,(code>>(8*i))&255] for i in range(width)]+[hi]
        assert all(p.covers[a] >> b & 1 for a,b in zip(chain,chain[1:]))
        restriction=0
        size=0
        for i,m in enumerate(ridgemasks):
            if code&m in old:
                restriction |= code & (255<<(8*i))
                size+=1
        assert j==0 or restriction not in old, (filename,j,chain,restriction)
        if j==0:
            assert size==0
        h[size]+=1
        subfaces=[0]
        for i in range(width):
            digit=code & (255<<(8*i))
            subfaces += [s|digit for s in subfaces]
        old.update(subfaces)
        facets.add(code)
    assert len(facets)==count[p.bottom]
    result={'file':filename,'elements':len(list(bits(inside))),'rank':p.rank[hi],
            'facets':len(facets),'faces_including_empty':len(old),
            'restriction_counts':[h[i] for i in range(width+1)],
            'sha256':hashlib.sha256(raw).hexdigest(),
            'seconds':time.monotonic()-start,'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (ROOT/(filename+'.audit.json')).write_text(json.dumps(result,indent=2))
    print(json.dumps(result),flush=True)


if __name__=='__main__':
    name=sys.argv[1]
    verify_file(name, ((1,1,1),(2,2,2)) if 'obstruction' in name else None)
