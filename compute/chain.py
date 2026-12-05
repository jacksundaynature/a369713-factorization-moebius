# Chain model on the equal-length layer: g(w,w)=1; g(nu,w) = - sum_{y} g(y,w) over y = nu + e (e in {0,1}^a, e != 0,
# as multisets), y <= w componentwise (sorted), and NOT (some bumped sizes p and p+1 both occur).
# Compare with exact mu_N (nrowt) for nu in {2..5}^a, w in {3..6}^a.
import subprocess, sys
from functools import lru_cache
from itertools import combinations_with_replacement as cwr, product
def mu(nu,w):
    o=subprocess.run(['./nrowt',','.join(map(str,nu)),','.join(map(str,w))],capture_output=True,text=True).stdout.strip()
    return int(o) if o else 0
def steps(nu):
    out={}
    for e in product((0,1),repeat=len(nu)):
        if not any(e): continue
        bumped={nu[i] for i in range(len(nu)) if e[i]}
        if any(p+1 in bumped for p in bumped): continue
        y=tuple(sorted((nu[i]+e[i] for i in range(len(nu))),reverse=True))
        out[y]=1
    return list(out)
def le(u,w): return all(x<=y for x,y in zip(u,w))
@lru_cache(None)
def g(nu,w):
    if nu==w: return 1
    if not le(nu,w): return 0
    return -sum(g(y,w) for y in steps(nu) if le(y,w))
ok=bad=0; ex=[]
for a in range(1,int(sys.argv[1])+1):
    for nu in cwr(range(2,6),a):
        nu=tuple(sorted(nu,reverse=True))
        for w in cwr(range(3,7),a):
            w=tuple(sorted(w,reverse=True))
            if not le(nu,w): continue
            m=mu(nu,w); c=g(nu,w)
            if m==c: ok+=1
            else:
                bad+=1
                if len(ex)<6: ex.append((nu,w,m,c))
print('ok',ok,'bad',bad,ex)
