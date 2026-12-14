"""Exhaust all intervals; minimize genuine unforced RAO/RCO failures."""
import collections
import gzip
import json
import resource
import sys
import time
from independent import Poset, Solver, ROOT, bits, popcount, verify_negative, verify_positive

shape=tuple(map(int,sys.argv[1].split(',')))
dual='--dual' in sys.argv[2:]
tag='_'.join(map(str,shape))+('_dual' if dual else '_rao')
p=Poset(shape)
start=time.monotonic()
bad=[]
sizes=collections.Counter()
rankcounts=collections.Counter()
states=0
tries=0
checked_positive_states=0
positive_file=gzip.open(ROOT/(tag+'_positive_states.jsonl.gz'),'wt')
for fixed in range(len(p.nodes)):
    # A single endpoint is fixed in each solver; upper filters at recursive x
    # do not depend on the initial lower endpoint in the oriented poset.
    o=p.interval(fixed,p.top,True) if dual else p.interval(p.bottom,fixed,False)
    solver=Solver(o)
    candidates=p.up[fixed] if dual else p.down[fixed]
    for root in bits(candidates):
        if root==fixed:
            continue
        lo,hi=(fixed,root) if dual else (root,fixed)
        n=popcount(p.up[lo]&p.down[hi])
        rank=p.rank[hi]-p.rank[lo]
        sizes[n]+=1
        rankcounts[rank]+=1
        inherited=next((b for b in bad if p.up[lo]>>b['lo']&1 and p.up[b['hi']]>>hi&1),None)
        if inherited is not None or solver.solve(root) is None:
            row={'lo':lo,'hi':hi,'size':n,'rank':rank,'lower':p.nodes[lo],'upper':p.nodes[hi],
                 'method':'interval heredity' if inherited is not None else 'exhaustive search'}
            bad.append(row)
            print('FAIL',json.dumps(row),flush=True)
    states+=len(solver.memo)
    tries+=solver.attempts
    positives=solver.certificate()['positive']
    checked_positive_states+=verify_positive(o,positives,root=False)
    positive_file.write(json.dumps({'fixed':fixed,'records':positives})+'\n')
    if fixed%100==0:
        print('progress',fixed,'states',states,'seconds',time.monotonic()-start,flush=True)
assert sum(sizes.values())==p.strict_intervals
positive_file.close()
bad.sort(key=lambda x:(x['size'],x['rank'],x['lo'],x['hi']))
if bad:
    b=bad[0]
    o=p.interval(b['lo'],b['hi'],dual)
    solver=Solver(o)
    assert solver.solve() is None
    cert=solver.certificate()['negative']
    replay=verify_negative(o,cert)
    (ROOT/(tag+'_minimal_rejection.json')).write_text(json.dumps({'shape':shape,'dual':dual,'interval':b,'nodes':p.nodes,'certificate':cert,'replay':replay},indent=2))
else:
    replay=None
result={'shape':shape,'dual':dual,'elements':len(p.nodes),'strict_intervals':p.strict_intervals,
        'bad':bad,'min_bad_size':bad[0]['size'] if bad else None,
        'min_bad_rank':min(x['rank'] for x in bad) if bad else None,
        'interval_rank_counts':dict(rankcounts),'states':states,'attempts':tries,'minimal_replay':replay,
        'independently_replayed_positive_states':checked_positive_states,
        'seconds':time.monotonic()-start,'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
(ROOT/(tag+'_interval_scan.json')).write_text(json.dumps(result,indent=2))
print('COMPLETE',json.dumps(result),flush=True)
