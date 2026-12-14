"""Replay a full shelling using independent packing-based order construction.

For each facet F let R consist of vertices opposite previously seen ridges.
The shelling axiom is exactly: R is a new face (with the usual first facet).
Store every face of each accepted facet. No shelling-search code is imported.
"""
import json, struct, sys, time, resource
from verify_certificates import partitions, refines

start=time.monotonic()
data=json.load(open('shell_nodes.json'))
p=[tuple(map(tuple,v)) for v in data['partitions']]
assert set(p)==partitions((3,3,3)) and len(set(p))==686
r=data['ranks'];local=data['local'];n=len(p)
top=int(sys.argv[2]) if len(sys.argv)>2 else n-1
D=r[top]-1
assert r==[9-len(v) for v in p]
assert all(local[i]==sum(r[j]==r[i] for j in range(i+1)) for i in range(n))
nodes={(r[i],local[i]):i for i in range(n)}
below={i for i in range(n) if refines(p[i],p[top])}
covers=[{j for j in below if r[j]==r[i]+1 and refines(p[i],p[j])} for i in range(n)]
counts=[0]*n;counts[top]=1
for i in range(top-1,-1,-1):counts[i]=sum(counts[j] for j in covers[i])
faces=set();seen_facets=set();restriction_sizes=[0]*(D+1);number=0
path=sys.argv[1] if len(sys.argv)>1 else 'shell_1_1.bin'
raw=open(path,'rb').read();assert len(raw)%8==0
for (f,) in struct.iter_unpack('<Q',raw):
    assert f not in seen_facets and f>>(8*D)==0
    seen_facets.add(f)
    chain=[0]+[nodes[(t, (f>>(8*(t-1)))&255)] for t in range(1,D+1)]+[top]
    assert all(b in covers[a] for a,b in zip(chain,chain[1:]))
    slots=[f&(255<<(8*t)) for t in range(D)]
    restriction=sum(v for v in slots if f^v in faces)
    if number:assert restriction and restriction not in faces,(number,f,restriction)
    else:assert restriction==0
    restriction_sizes[sum(bool(restriction&v) for v in slots)]+=1
    subs=[0]
    for v in slots:subs += [s|v for s in subs]
    faces.update(subs);number+=1
assert number==counts[0]
if top==n-1:assert number==482598
out={'file':path,'status':'PASS','facets':number,'faces_including_empty':len(faces),
     'top_index':top,'interval_elements':len(below),
     'restriction_size_counts':restriction_sizes,'seconds':time.monotonic()-start,
     'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
json.dump(out,open(path+'.verification.json','w'),indent=2)
print(json.dumps(out,indent=2))
