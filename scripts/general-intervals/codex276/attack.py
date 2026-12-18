"""Independent finite searches for REQ-276. Standard library only."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
import hashlib, json, sys, time, resource, signal

signal.signal(signal.SIGALRM, lambda *args: (_ for _ in ()).throw(TimeoutError('wall limit')))
signal.alarm(1100)

def counter_le(a,b):
    return all(n<=b[x] for x,n in a.items())

def subbags(w, minimum=0):
    c=Counter(w); items=sorted(c)
    for ns in product(*(range(c[x]+1) for x in items)):
        if sum(ns)>=minimum:
            yield tuple(x for x,n in zip(items,ns) for _ in range(n))

@lru_cache(maxsize=12000)
def partitions(w):
    if not w: return ((),)
    x=w[-1]; out=set()
    for p in partitions(w[:-1]):
        out.add(tuple(sorted(p+((x,),))))
        for g in set(p):
            q=list(p); q.remove(g); q.append(tuple(sorted(g+(x,))))
            out.add(tuple(sorted(q)))
    return tuple(sorted(out))

def value(p): return tuple(sorted(map(sum,p)))
def raw(p): return tuple(g for g in p if len(g)>1)
def group_set(rs): return set(g for r in rs for a in r for g in subbags(a,2))

def realize(w,y):
    """All unordered multiset partitions with specified sums, using MITM."""
    cc=Counter(w); vs=sorted(cc); mid=len(vs)//2
    def half(keys):
        ans=defaultdict(list)
        for ns in product(*(range(cc[x]+1) for x in keys)):
            g=tuple(x for x,n in zip(keys,ns) for _ in range(n))
            ans[sum(g)].append(g)
        return ans
    a,b=half(vs[:mid]),half(vs[mid:]); candidates={}
    for t in set(y):
        candidates[t]=sorted(g+h for s,gs in a.items() for g in gs for h in b.get(t-s,[]) if g or h)
    ys=tuple(sorted(y,key=lambda t:(len(candidates[t]),t)))
    out=set()
    def visit(i,remaining,rs):
        if i==len(ys):
            if not remaining: out.add(tuple(sorted(rs)))
            return
        t=ys[i]
        for g in candidates[t]:
            cg=Counter(g)
            if counter_le(cg,remaining):
                visit(i+1,remaining-cg,rs+(g,))
    visit(0,cc,())
    return tuple(sorted(out))

def interval(w,y,rs=None,cap=1000000):
    if rs is None: rs=realize(w,y)
    fams=set()
    for r in rs:
        for pp in product(*(partitions(g) for g in r)):
            fams.add(tuple(sorted(g for p in pp for g in p if len(g)>1)))
            if len(fams)>cap: return None
    fibers=defaultdict(list); wc=Counter(w)
    for f in fams:
        rem=wc-Counter(x for g in f for x in g)
        z=tuple(sorted(tuple(rem.elements())+tuple(map(sum,f))))
        fibers[z].append(f)
    zs=sorted(fibers,key=lambda z:(len(w)-len(z),z)); ids={z:i for i,z in enumerate(zs)}
    rank=[len(w)-len(z) for z in zs]; up=[set() for z in zs]; down=[set() for z in zs]
    for i,z in enumerate(zs):
        for j in range(len(z)):
            for k in range(j+1,len(z)):
                v=tuple(sorted(z[:j]+z[j+1:k]+z[k+1:]+(z[j]+z[k],)))
                if v in ids:
                    t=ids[v]; up[i].add(t); down[t].add(i)
    rawr=Counter()
    for z,fs in fibers.items(): rawr[len(w)-len(z)]+=len(fs)
    inv=(len(rs),tuple(rawr[i] for i in range(max(rank)+1)),tuple(tuple(sorted(len(fibers[z]) for z in zs if len(w)-len(z)==i)) for i in range(max(rank)+1)))
    return {'w':w,'y':y,'rs':rs,'zs':zs,'rank':rank,'up':up,'down':down,'inv':inv,'fams':fams,'fibers':fibers}

def colors(p):
    n=len(p['zs']); rank=p['rank']; up=p['up']; dn=p['down']
    c=[str((rank[i],len(up[i]),len(dn[i]))) for i in range(n)]
    for _ in range(4):
        c=[hashlib.sha256(repr((c[i],sorted(c[j] for j in up[i]),sorted(c[j] for j in dn[i]))).encode()).hexdigest() for i in range(n)]
    return c

def signature(p):
    if 'colors' not in p: p['colors']=colors(p)
    return tuple(sorted(Counter(p['colors']).items()))

def iso(p,q, fiber=False):
    if signature(p)!=signature(q): return None
    n=len(p['zs']); cc=defaultdict(list)
    for j,c in enumerate(q['colors']): cc[c].append(j)
    domains=[cc[c] for c in p['colors']]
    if fiber:
        domains=[[j for j in ds if len(p['fibers'][p['zs'][i]])==len(q['fibers'][q['zs'][j]])] for i,ds in enumerate(domains)]
    mp={}; used=set()
    def admissible(i,j):
        return all(((a in p['up'][i])==(b in q['up'][j]) and (a in p['down'][i])==(b in q['down'][j])) for a,b in mp.items())
    def rec():
        if len(mp)==n: return dict(mp)
        best=None; opts=None
        for i in range(n):
            if i in mp: continue
            ds=[j for j in domains[i] if j not in used and admissible(i,j)]
            if not ds:return None
            if opts is None or len(ds)<len(opts): best,opts=i,ds
            if len(ds)==1:break
        for j in opts:
            mp[best]=j; used.add(j)
            ans=rec()
            if ans is not None:return ans
            used.remove(j); del mp[best]
        return None
    ans=rec()
    if ans is not None:
        assert len(set(ans.values()))==n
        assert all({ans[j] for j in p['up'][i]}==q['up'][ans[i]] for i in range(n))
    return ans

def light(p):
    return {k:v for k,v in p.items() if k not in ('fams','fibers','rs')}

def search(vmax,nmin,nmax,rankmax):
    start=time.monotonic(); buckets=defaultdict(list); counts=Counter(); profile=Counter()
    for n in range(nmin,nmax+1):
        for w in combinations_with_replacement(range(1,vmax+1),n):
            counts['W']+=1
            tops=defaultdict(list)
            for p in partitions(w):
                if all(len(g)>=2 for g in p):
                    y=value(p)
                    if not (set(y)&set(w)) and n-len(y)<=rankmax: tops[y].append(p)
            for y,rs in tops.items():
                if any(sum(g) in w for a in {g for r in rs for g in r} for g in subbags(a,2)):continue
                counts['intervals']+=1
                p=interval(w,y,rs,cap=10000)
                if p is None:counts['cap_skip']+=1; continue
                profile[len(rs)]+=1
                key=signature(p); found=False
                for q in buckets[key]:
                    counts['iso_tests']+=1
                    mp=iso(p,q)
                    if mp is not None:
                        counts['isomorphic_to_representative']+=1; found=True
                        if p['inv']!=q['inv']:
                            result={'p':{'w':w,'y':y,'invariant':p['inv']},'q':{'w':q['w'],'y':q['y'],'invariant':q['inv']},'map':mp,'counts':dict(counts)}
                            print('COUNTEREXAMPLE',json.dumps(result),flush=True)
                            with open('counterexample.json','w') as f:json.dump(result,f)
                            return
                        break
                if not found:
                    counts['isomorphism_classes']+=1
                    buckets[key].append(light(p))
            if counts['W']%100==0:
                print('progress',dict(counts),'seconds',round(time.monotonic()-start,2),flush=True)
        print('completed_n',n,dict(counts),flush=True)
    print('FINAL',json.dumps({'counts':dict(counts),'realization_profile':dict(profile),'seconds':time.monotonic()-start,'rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}),flush=True)

if __name__=='__main__':
    if sys.argv[1]=='search':search(*map(int,sys.argv[2:]))


def resolution_signature(p):
    """A necessary invariant of the full ordered quotient diagram D -> P."""
    fs=sorted(p['fams'],key=lambda f:(sum(len(g)-1 for g in f),f)); fi={f:i for i,f in enumerate(fs)}
    d=len(fs); zs=p['zs']; zi={z:d+i for i,z in enumerate(zs)}; wc=Counter(p['w'])
    up=[set() for _ in range(d+len(zs))];dn=[set() for _ in up]
    rr=[(0,sum(len(g)-1 for g in f)) for f in fs]+[(1,r) for r in p['rank']]
    for i,f in enumerate(fs):
        left=wc-Counter(x for g in f for x in g)
        blocks=list(f)+[(x,) for x in left.elements()]
        z=tuple(sorted(map(sum,blocks)));up[i].add(zi[z])
        for j in range(len(blocks)):
            for k in range(j+1,len(blocks)):
                h=tuple(sorted(blocks[j]+blocks[k]));nf=tuple(sorted([g for t,g in enumerate(blocks) if t not in (j,k) and len(g)>1]+[h]))
                if nf in fi:up[i].add(fi[nf])
    for i,uu in enumerate(p['up']):up[d+i].update(d+j for j in uu)
    for i,uu in enumerate(up):
        for j in uu:dn[j].add(i)
    obj={'zs':list(range(len(up))),'rank':rr,'up':up,'down':dn}
    return signature(obj)
