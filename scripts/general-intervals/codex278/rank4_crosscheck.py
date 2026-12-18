"""Independent occurrence-partition reconstruction over a bounded integer range."""
import sys,os,json,time,signal,resource
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'prev'))
from engine import Pair
from rank4_enum import signature
from rank4_classify import freeze
from functools import lru_cache
from itertools import combinations_with_replacement,product
from collections import defaultdict,Counter

@lru_cache(None)
def labeled(n):
    if not n:return ((),)
    out=[]
    for p in labeled(n-1):
        out.append(p+((n-1,),))
        for i,g in enumerate(p):out.append(p[:i]+(g+(n-1,),)+p[i+1:])
    return tuple(out)

@lru_cache(maxsize=40000)
def class_families(c):
    return tuple({tuple(sorted(tuple(sorted(c[i] for i in g)) for g in part if len(g)>1)) for part in labeled(len(c))})

@lru_cache(maxsize=40000)
def forbidden(c,w):
    return any(sum(c[i] for i in range(len(c)) if bits>>i&1) in w for bits in range(1<<len(c)) if bin(bits).count("1")>=2)

def main(lo,hi):
    t=time.monotonic();data=json.load(open('rank4-census.json'));index={freeze(r['key']):r for r in data['records']};counts=Counter();seen=set();iso=set();small={};tables=[]
    for n in range(5,9):
        bc=Counter();bk=set();bi=set()
        pats=[p for p in labeled(n) if len(p)==n-4 and all(len(g)>1 for g in p)]
        for w in combinations_with_replacement(range(lo,hi+1),n):
            rr=defaultdict(set)
            for pat in pats:
                r=tuple(sorted(tuple(w[i] for i in g) for g in pat));y=tuple(sorted(map(sum,r)))
                if set(y).intersection(w):continue
                rr[y].add(r)
            for y,rs in rr.items():
                if any(forbidden(c,w) for r in rs for c in r):continue
                p=Pair(w,y);assert set(p.realizations)==rs
                fs=set()
                for r in rs:
                    for choices in product(*(class_families(c) for c in r)):
                        fs.add(tuple(sorted(g for f in choices for g in f)))
                assert p.families()==fs
                def ev(f):
                    left=list(w)
                    for g in f:
                        for v in g:left.remove(v)
                    return tuple(sorted(left+[sum(g) for g in f]))
                q={f:ev(f) for f in fs};nodes=set(q.values());pos=p.poset();assert set(pos.nodes)==nodes
                covers=set()
                for f in fs:
                    for j,c in enumerate(f):
                        for part in labeled(len(c)):
                            if len(part)!=2:continue
                            h=tuple(sorted(f[:j]+f[j+1:]+tuple(tuple(c[k] for k in b) for b in part if len(b)>1)))
                            assert h in fs
                            covers.add((q[h],q[f]))
                assert covers=={(pos.nodes[i],pos.nodes[j]) for j,ds in enumerate(pos.down) for i in ds}
                key=signature(p);assert key in index,('missing type',w,y,key)
                rec=index[key];assert rec['D']==len(fs) and tuple(rec['profile'])==pos.profile
                bc['intervals']+=1;bc['noninjective']+=len(fs)!=len(nodes);bc['multiple_realizations']+=len(rs)>1
                seen.add(key);bk.add(key);bi.add(rec['iso']);iso.add(rec['iso'])
                if rec['iso'] not in small:small[rec['iso']]=dict(w=w,y=y)
        counts.update(bc);row=dict(n=n,**bc,types_covered=len(bk),classes_covered=len(bi));tables.append(row);print('ROW',json.dumps(row),flush=True)
    out=dict(range=[lo,hi],table=tables,counts=dict(counts),types_covered=len(seen),classes_covered=len(iso),small_reps=small,elapsed=round(time.monotonic()-t,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    with open(f'crosscheck-{lo}-{hi}.json','w') as f:json.dump(out,f)
    print('RESULT',json.dumps({k:v for k,v in out.items() if k!='small_reps'}),flush=True)
if __name__=='__main__':
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
    main(int(sys.argv[1]),int(sys.argv[2]))
