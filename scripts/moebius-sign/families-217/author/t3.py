import sys, itertools
from vp import *
from collections import defaultdict
def unit(n,i):
    v=[0]*n; v[i]=1; return tuple(v)
def normal_W_3(m):
    """normal lower endpoints for (3,2^m) with a in three separate blocks, up to relabelling doubled colours.
    coords: 0=a, 1..m doubled.  Each a-block: a or a+x_i; each x_i has two occurrences."""
    n=m+1
    res=set()
    # choose decoration: assign each of 3 a-units either None or a doubled colour index; each colour used at most twice
    for dec in itertools.product(range(m+1),repeat=3):
        cnt=defaultdict(int)
        for d in dec:
            if d: cnt[d]+=1
        if any(c>2 for c in cnt.values()): continue
        blocks=[]
        for d in dec:
            b=list(unit(n,0))
            if d: b[d]+=1
            blocks.append(tuple(b))
        for i in range(1,m+1):
            for _ in range(2-cnt[i]): blocks.append(unit(n,i))
        # canonical up to permuting doubled colours
        best=None
        for perm in itertools.permutations(range(1,m+1)):
            bb=norm([tuple([b[0]]+[b[perm[j]-1+1] for j in range(m)]) for b in blocks])
            if best is None or bb<best: best=bb
        res.add(best)
    return sorted(res)
def test(W, which):
    """recolour the a of block index `which` (in W as listed) to a new simple coordinate appended at end"""
    n=len(W[0])
    Ws=[]
    for k,b in enumerate(W):
        b2=list(b)+[0]
        if k==which:
            b2[0]-=1; b2[-1]+=1
        Ws.append(tuple(b2))
    mW=mobius_upper(W); mS=mobius_upper(Ws)
    e=defaultdict(int)
    for p,val in mS.items():
        y=norm([tuple([b[0]+b[-1]]+list(b[1:-1])) for b in p])
        e[y]+=val
    bad=[(y,mW[y],e[y]) for y in mW if mW[y]!=e[y]]
    signbad=[y for y in mW if not sign_ok(norm(W),y,mW[y])]
    return len(mW),bad,signbad
m=int(sys.argv[1])
for W in normal_W_3(m):
    W=list(W)
    ablocks=[k for k,b in enumerate(W) if b[0]==1]
    out=[]
    for k in ablocks:
        n,bad,sb=test(W,k)
        out.append(len(bad))
    print(W, n, out, len(sb))
