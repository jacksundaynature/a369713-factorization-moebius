"""Independent packing cross-checks within the requested local and mass <= 8 scopes."""
import referee as R
import functools as F, itertools as I, collections as C, json, time, resource
@F.lru_cache(None)
def capacity_elements(b):
    ms=sorted(c for c in I.product(*(range(v+1) for v in b)) if sum(c)>=2)
    out=set()
    def rec(rem,start,z):
        out.add(z)
        for i in range(start,len(ms)):
            c=ms[i]
            if R.vec_le(c,rem):rec(tuple(x-y for x,y in zip(rem,c)),i,z+(c,))
    rec(b,0,());return out

def packed_elements(t):
    out={()}
    for b in t:out={tuple(sorted(z+w)) for z in out for w in capacity_elements(b)}
    return out
@F.lru_cache(None)
def packs(z,w):
    if not z:return True
    b=z[-1]
    for c in set(w):
        if R.vec_le(b,c):
            other=list(w);other.remove(c);rem=tuple(x-y for x,y in zip(c,b))
            if sum(rem)>=2:other.append(rem)
            if packs(z[:-1],tuple(sorted(other))):return True
    return False

ss=['u3v,u2','u4v,u2','u2v,u3','u2v,uvw','u2v,u2w2','u2v,uv3','u2v,u2wa',
'u2v,u2w,u2a','u2v,uv2,v2','u2v,u2w,uw','u5','u3,u2','u3,u3','u4,u2','u2v,u2','u2v,uv','u2v,uv2','u2v,u2w','u2v,u2v']
aa=['u2','uv','uv2','u2w','u2v']
ss+=['u2v,'+a+','+b for i,a in enumerate(aa) for b in aa[i:]]
ntests=0
for s in ss:
    p=R.Poset(R.parse(s));down=[]
    for i,l in enumerate(p.lo):down.append({i}.union(*(down[j] for j in l)))
    assert set(p.el)==packed_elements(p.top),s
    for i,z in enumerate(p.el):
        for j,w in enumerate(p.el):
            assert packs(z,w)==(i in down[j]),(s,z,w)
            ntests+=1
    packs.cache_clear()
print('LOCAL_PACKING',len(ss),'targets',ntests,'ordered pairs PASS',flush=True)
counts=C.Counter();maxnf=0;changed=0;cbase=0
for t in R.tops_mass(8):
    R.ck();p=R.Poset(t)
    assert set(p.el)==packed_elements(t),R.fmt(t)
    counts[R.mass(t)]+=1;maxnf=max(maxnf,R.mass(R.nf(t)));cbase+=len(t)>=2 and R.rank(t)<=4
print('MASS_MODEL',dict(counts),'max_normal_form_mass',maxnf,'C_base_multiblock',cbase,'PASS',flush=True)
for s in ['u2v','u3v','u4','u5']:
    p=R.Poset(R.parse(s));fs=list(R.isos(p,p));gs=[f for f in fs if R.good(p,p,f)]; induced=0
    for f in gs:
        psi={z[0]:p.el[f[i]][0] for i,z in enumerate(p.el) if len(z)==1}
        assert all(tuple(sorted(psi[b] for b in z))==p.el[f[i]] for i,z in enumerate(p.el))
        induced+=1
    print('LOCAL_GOOD',s,len(fs),len(gs),induced,flush=True)
for name in ['s2','p44','tiny']:
    data=json.loads(next(l[7:] for l in open(name+'.log') if l.startswith('RESULT ')))
    print('SUMMARY',name,'sources',len(data),'partners',sum(len(v) for v in data.values()),'isos',sum(row['isomorphisms'] for v in data.values() for row in v),'eligible',sum(row['eligible'] for v in data.values() for row in v),'fixable',sum(row['fixable'] for v in data.values() for row in v),'eligible_fixable',sum(row['fixable_eligible'] for v in data.values() for row in v),flush=True)
print('DONE seconds',round(time.monotonic()-R.START,3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)

# The four R2 base cases are also within the mass <= 8 audit.
for k in (3,4):
 for eps in (0,1):
  s='u'+str(k)+('v' if eps else '');t='u2,u'+str(k-1)+('v' if eps else '')
  p,q=R.Poset(R.parse(s)),R.Poset(R.parse(t));fs=list(R.isos(p,q));equivariant=0
  a=(1,1) if eps else None
  for f in fs:
   good=True
   if eps:
    for left,right,g in [(p,q,f),(q,p,tuple(f.index(j) for j in range(len(f))))]:
     for i,z in enumerate(left.el):
      za=tuple(sorted(z+(a,)))
      if za in left.idx and tuple(sorted(right.el[g[i]]+(a,)))!=right.el[g[left.idx[za]]]:good=False
   equivariant+=good
  print('R2_BASE',s,t,len(fs),equivariant,flush=True)
print('FINAL_DONE seconds',round(time.monotonic()-R.START,3),'maxrss',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
