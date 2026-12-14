"""Find cardinality-minimal RCO obstruction by exhaustive ascending-size scan."""
import json
import gzip
import resource
import time
from independent import ROOT, Poset, Solver, bits, popcount, verify_negative, verify_positive

start=time.monotonic()
p=Poset((3,3,3))
intervals=sorted((popcount(p.up[u]&p.down[v]),p.rank[v]-p.rank[u],u,v)
                 for u in range(len(p.nodes)) for v in bits(p.up[u]&~(1<<u)))
solvers={}
minimum=None
bad=[]
positive=0
for n,r,u,v in intervals:
    if minimum is not None and n>minimum:
        break
    if u not in solvers:
        solvers[u]=Solver(p.interval(u,p.top,True))
    solver=solvers[u]
    if solver.solve(v) is None:
        minimum=n
        bad.append({'lo':u,'hi':v,'size':n,'rank':r,'lower':p.nodes[u],'upper':p.nodes[v]})
        print('FAIL',json.dumps(bad[-1]),flush=True)
    else:
        positive+=1
assert bad
b=bad[0]
o=p.interval(b['lo'],b['hi'],True)
solver=Solver(o)
assert solver.solve() is None
cert=solver.certificate()['negative']
replay=verify_negative(o,cert)
(ROOT/'333_dual_smallest_rejection.json').write_text(json.dumps({'interval':b,'nodes':p.nodes,'certificate':cert,'replay':replay},indent=2))
# Check every lower-rank interval, including any larger-cardinality interval.
rank=b['rank']
rank_positive=0
lower_rank_bad=[]
for n,r,u,v in intervals:
    if r>=rank:
        continue
    if u not in solvers:
        solvers[u]=Solver(p.interval(u,p.top,True))
    if solvers[u].solve(v) is None:
        lower_rank_bad.append((n,r,u,v))
    else:
        rank_positive+=1
replayed=0
with gzip.open(ROOT/'333_dual_minimality_positive_states.jsonl.gz','wt') as out:
    for fixed,solver in solvers.items():
        records=solver.certificate()['positive']
        replayed+=verify_positive(solver.o,records,root=False)
        out.write(json.dumps({'fixed':fixed,'records':records})+'\n')
result={'smallest_size':minimum,'minimal_intervals':bad,'positive_size_at_most_minimum':positive,
        'lower_rank_positive':rank_positive,'lower_rank_bad':lower_rank_bad,'replay':replay,
        'independently_replayed_positive_states':replayed,
        'seconds':time.monotonic()-start,'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(ROOT/'333_dual_minimum.json').write_text(json.dumps(result,indent=2))
print(json.dumps(result),flush=True)
