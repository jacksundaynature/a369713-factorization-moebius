"""Exhaustively check marked splitting on all upper intervals, without chains."""
from topology import *
import resource, signal
signal.alarm(840)
shape=(2,2,2,2,1)
P=Poset(bottom(shape)); mark=4
marked=[next(b for b in p if b[mark]) for p in P.p]
checks=Counter(); mu=[0]*P.N;mu[P.top]=1
for lo in range(P.top-1,-1,-1):
 mu[lo]=-sum(mu[j] for j in bits(P.up[lo]&~(1<<lo)))
 W=P.p[lo]; k=len(W); want=math.factorial(k-1)
 for m in Counter(b for b in W if not b[mark]).values():want//=math.factorial(m)
 assert mu[lo]==(-1)**(k-1)*want
 checks['upper_intervals']+=1
 if k==2:continue
 w=marked[lo]
 atoms={j for j in P.cov[lo] if marked[j]!=w}
 D=P.interval(lo,P.top)&~sum(1<<j for j in atoms)
 def det(j):
  pp=list(P.p[j]);pp.remove(marked[j]);pp.append(w)
  if marked[j]!=w:pp.append(sub(marked[j],w))
  return P.idx[canon(pp)]
 q=det(P.top);dd={j:det(j) for j in bits(D)}
 assert q in dd
 for j,t in dd.items():
  assert t in dd and dd[t]==t and ((P.up[t]>>j)&1) and ((P.up[t]>>q)&1)
  checks['map_vertices']+=1
  for h in P.cov[j]:
   if h in dd:
    assert (P.up[t]>>dd[h])&1
    checks['monotone_cover_checks']+=1
 assert atoms=={j for j in bits(P.interval(lo,P.top)) if det(j)==lo}
checks['nodes']=P.N;checks['full_sphere_count']=abs(mu[0])
checks['maxrss_bytes']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
open('upper_22221.json','w').write(json.dumps(dict(checks),indent=2)+'\n')
print(json.dumps(dict(checks)),flush=True)
