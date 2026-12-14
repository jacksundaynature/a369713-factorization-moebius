"""Check the unique-top-fibre assertions in the detachment comparison."""
import sys,json,time,itertools
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-190']
from topology import Poset,bottom,canon
from verify194 import setparts,sums,abstract
stats={'atom_configurations':0,'off_diagonal_configurations':0,'together_top_fibres':0}
for m in range(2,5):
    W0=bottom((2,)*m);x=m-1
    configs=[]
    def merged(p,i,j):
        return canon([b for k,b in enumerate(p) if k not in (i,j)]+[tuple(a+b for a,b in zip(p[i],p[j]))])
    for a in range(m-1):
        ix=next(i for i,b in enumerate(W0) if b[x]);ia=next(i for i,b in enumerate(W0) if b[a])
        configs.append(('atom',merged(W0,ix,ia)))
    for a in range(m-1):
        for b in range(a):
            p=W0
            for c in (a,b):
                ix=next(i for i,w in enumerate(p) if w[x] and sum(w)==1)
                ia=next(i for i,w in enumerate(p) if w[c] and sum(w)==1)
                p=merged(p,ix,ia)
            configs.append(('off_diagonal',p))
    for kind,W in configs:
        stats[kind+'_configurations']+=1;fib={}
        for p in setparts(len(W)):fib.setdefault(sums(p,W),set()).add(abstract(p,W))
        for v,lifts in fib.items():
            if any(b[x]==2 for b in v):
                assert len(lifts)==1,(m,kind,W,v,lifts)
                stats['together_top_fibres']+=1
json.dump(stats,open('link_verification.json','w'),indent=2);print(json.dumps(stats))
