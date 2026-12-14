"""Independent vector-partition enumeration, packing order, and plain matrices."""
import sys,json,itertools,time,resource,signal
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-187']
from functools import lru_cache
from a_direct_matrices import reduce_matrix,faces_dimension
from a_posets import face_counts
from topology import Poset,bottom,bits
from audit import beat
signal.alarm(840)

def vector_partitions(shape):
    vecs=sorted(v for v in itertools.product(*(range(a+1) for a in shape)) if any(v))
    def rec(rem,start):
        if not any(rem):yield ();return
        for k in range(start,len(vecs)):
            v=vecs[k]
            if all(x<=y for x,y in zip(v,rem)):
                for p in rec(tuple(y-x for x,y in zip(v,rem)),k):yield (v,)+p
    return sorted(rec(shape,0),key=lambda p:(-len(p),p))

@lru_cache(maxsize=200000)
def packing(sources,targets):
    if not sources:return not targets
    if len(sources)<len(targets):return False
    if sources==targets:return True
    # Cancel an equal source/target only when it is a unit vector.
    x=max(sources,key=lambda x:(sum(x),x)); ss=list(sources);ss.remove(x);ss=tuple(ss)
    seen=set()
    for j,t in enumerate(targets):
        if t in seen:continue
        seen.add(t)
        if all(a<=b for a,b in zip(x,t)):
            rem=tuple(b-a for a,b in zip(x,t)); ts=list(targets);ts.pop(j)
            if any(rem):ts.append(rem)
            if packing(ss,tuple(sorted(ts))):return True
    return False

def order_audit(shape):
    start=time.monotonic();ps=vector_partitions(shape);P=Poset(bottom(shape));assert ps==P.p
    comparisons=0
    for i,p in enumerate(ps):
        for j,q in enumerate(ps):
            if i>j:continue
            got=packing(p,q);want=bool((P.up[i]>>j)&1);assert got==want,(shape,p,q)
            comparisons+=1
    packing.cache_clear()
    out=dict(shape=shape,nodes=P.N,comparisons=comparisons,seconds=time.monotonic()-start)
    print('ORDER',json.dumps(out),flush=True);return out

def plain_obstruction(shape,which=-2):
    start=time.monotonic();d=json.load(open('audit_'+'_'.join(map(str,shape))+'.json'));w=d['bad'][which]
    lower=tuple(tuple(x) for x in w['lower']);upper=tuple(tuple(x) for x in w['upper'])
    ps=vector_partitions(shape)
    inside=[p for p in ps if p!=lower and p!=upper and packing(lower,p) and packing(p,upper)]
    up=[0]*len(inside);down=[0]*len(inside)
    for i,p in enumerate(inside):
        for j in range(i+1,len(inside)):
            if packing(p,inside[j]):up[i]|=1<<j;down[j]|=1<<i
    # Beat reductions are independently checked against the full order relation.
    active=(1<<len(inside))-1;deletions=[]
    while True:
        old=active
        for i in list(bits(active)):
            low=down[i]&active;high=up[i]&active
            candidates=[('down',j) for j in bits(low) if low&~(down[j]|(1<<j))==0]
            candidates += [('up',j) for j in bits(high) if high&~(up[j]|(1<<j))==0]
            if candidates:deletions.append([i,*candidates[0]]);active^=1<<i
        if old==active:break
    f=face_counts(up,active); assert sum(f)<1500000,('face guard',f)
    previous={():0};records=[]
    for degree,n in enumerate(f):
        current={s:i for i,s in enumerate(faces_dimension(up,active,degree+1))};assert len(current)==n
        cols=[{previous[s[:i]+s[i+1:]]:(-1)**i for i in range(degree+1)} for s in current]
        r,tor,units,res=reduce_matrix(cols,len(previous))
        records.append(dict(degree=degree,rows=len(previous),cols=n,rank=r,torsion=tor,residual=res))
        previous=current
    H={}
    for k,n in enumerate(f):
        r=n-records[k]['rank']-(records[k+1]['rank'] if k+1<len(f) else 0)
        tor=records[k+1]['torsion'] if k+1<len(f) else []
        if r or tor:H[str(k)]=[r,tor]
    assert H==w['H'],(H,w['H'])
    out=dict(shape=shape,lower=lower,upper=upper,rank=w['rank'],vertices=len(inside),core_vertices=bin(active).count('1'),fvector=f,H=H,matrices=records,beat_deletions=deletions,seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    json.dump(out,open('plain_'+'_'.join(map(str,shape))+'.json','w'));print('PLAIN',json.dumps({k:v for k,v in out.items() if k not in ['matrices','beat_deletions']}),flush=True)
    return out

if __name__=='__main__':
    outs=[order_audit(s) for s in [(14,),(7,3),(3,3,3),(15,),(8,2)]]
    json.dump(outs,open('independent_order.json','w'))
    plain_obstruction((8,2),0)
    plain_obstruction((15,),-2)
