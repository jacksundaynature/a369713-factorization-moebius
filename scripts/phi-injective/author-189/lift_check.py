"""Enumerate actual binary-merge lifts of critical chains, independently of signs."""
import sys
sys.dont_write_bytecode=True
import itertools,collections,json,time,resource
from comb_rank import words

def canon(p):return tuple(sorted(p))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def critical(mu,w):
    r=len(mu); units=[tuple(int(i==j) for i in range(r+2)) for j in range(r+2)]
    # w uses r for y; x has its own coordinate r+1.
    remaining=[units[c] for c in w]; block=units[r+1]; out=[]
    for j,c in enumerate(w[:-1]):
        block=add(block,units[c]); remaining.remove(units[c]); out.append(canon([block]+remaining))
    return tuple(out)
def recolour(p):return canon(b[:-2]+(b[-2]+b[-1],) for b in p)
def swap(p):return canon(b[:-2]+(b[-1],b[-2]) for b in p)
def lifts(p):
    out=set()
    for j,b in enumerate(p):
        if b[-1]:
            out.add(canon(v[:-1]+(v[-1]-int(i==j),int(i==j)) for i,v in enumerate(p)))
    return sorted(out)
def covers(p,q):
    return any(canon([b for k,b in enumerate(p) if k not in (i,j)]+[add(p[i],p[j])])==q for i in range(len(p)) for j in range(i))
def verify(mu):
    ws=words(mu+(1,)); fixed=0; total_lifts=0; images=set()
    for w in ws:
        c=critical(mu,w); im=tuple(map(recolour,c)); assert im not in images;images.add(im)
        paths=[(p,) for p in lifts(im[0])]
        for v in im[1:]:paths=[ch+(p,) for ch in paths for p in lifts(v) if covers(ch[-1],p)]
        expected={c,tuple(map(swap,c))}; assert set(paths)==expected,(mu,w,paths,expected)
        fixed+=len(expected)==1;total_lifts+=len(paths)
    return dict(mu=mu,critical_chains=len(ws),fixed_chains=fixed,lift_chains=total_lifts,all_orbit_counts_one=True)
def partitions(n,limit=None):
    if not n:yield ();return
    for a in range(min(n,limit or n),1-1,-1):
        for q in partitions(n-a,a):yield (a,)+q
if __name__=='__main__':
    t=time.monotonic()
    shapes=[mu for n in range(1,7) for mu in partitions(n)]
    shapes+= [(7,),(5,2),(3,2,2),(3,3,2)]
    result=[verify(mu) for mu in shapes]
    out=dict(results=result,shapes=len(result),critical_chains=sum(r['critical_chains'] for r in result),seconds=time.monotonic()-t,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    json.dump(out,open('lift_validation.json','w'),indent=2)
    print(json.dumps({k:v for k,v in out.items() if k!='results'}))
