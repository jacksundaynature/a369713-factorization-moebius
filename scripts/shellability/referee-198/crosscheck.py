"""Cross-check order construction, the exact solver, and shape-list consistency."""
import functools
import itertools
import json
from independent import Poset, Solver, Order, ROOT, DATA, bits, mask, popcount, partitions

results={}
shapes={tuple(json.loads(f.read_text())['shape']) for f in DATA.glob('rao_*.json')}
shapes.update([(2,2,1),(3,2,1),(3,3,1)])
order_rows=[]
for shape in sorted(shapes):
    p=Poset(shape)
    reach=[0]*len(p.nodes)
    for x in reversed(range(len(p.nodes))):
        part=p.nodes[x]
        merged=set()
        for i in range(len(part)):
            for j in range(i+1,len(part)):
                block=tuple(a+b for a,b in zip(part[i],part[j]))
                target=tuple(sorted(tuple(b for k,b in enumerate(part) if k not in (i,j))+(block,)))
                merged.add(p.index[target])
        assert mask(merged)==p.covers[x]
        reach[x]=1<<x
        for y in merged:
            reach[x] |= reach[y]
        assert reach[x]==p.up[x]
    order_rows.append({'shape':shape,'elements':len(p.nodes),'all_pair_comparisons':len(p.nodes)**2})
results['orders']=order_rows

# Exhaust every rank-three bounded poset with 3 atoms and 3 coatoms
# and no isolated atom/coatom. Compare permutation recursion with prefix-set search.
class Small:
    pass
tested=0
for graph in range(1<<9):
    if any(not(graph>>(3*i)&7) for i in range(3)):
        continue
    if any(not any(graph>>(3*i+j)&1 for i in range(3)) for j in range(3)):
        continue
    s=Small()
    s.up=[0]*8
    s.covers=[0]*8
    s.covers[0]=mask(range(1,4))
    for i in range(3):
        s.covers[i+1]=mask(j+4 for j in range(3) if graph>>(3*i+j)&1)
    for j in range(4,7):
        s.covers[j]=1<<7
    for x in reversed(range(8)):
        s.up[x]=1<<x
        for y in bits(s.covers[x]):
            s.up[x] |= s.up[y]
    o=Order(s,(1<<8)-1,0,7)
    @functools.lru_cache(None)
    def brute(x,first):
        atoms=list(bits(o.cov[x]))
        for seq in itertools.permutations(atoms):
            if mask(seq[:popcount(first)])!=first:
                continue
            valid=True
            for j,a in enumerate(seq):
                forced=mask(z for z in bits(o.cov[a]) if any(o.up[b]>>z&1 for b in seq[:j]))
                for b in seq[:j]:
                    for y in bits(o.up[a]&o.up[b]):
                        if not any(o.up[z]>>y&1 for z in bits(forced)):
                            valid=False
                if not valid or not brute(a,forced):
                    valid=False
                    break
            if valid:
                return True
        return False
    solver=Solver(o)
    for first in range(8):
        forced=mask(i+1 for i in range(3) if first>>i&1)
        assert (solver.solve(0,forced) is not None)==brute(0,forced)
        tested+=1
results['permutation_crosscheck_states']=tested

def contained(core,base):
    return len(core)<=len(base) and all(a<=b for a,b in zip(core,base))
counts=[]
for n in range(1,11):
    shapes_n=[tuple(sorted((b[0] for b in p),reverse=True)) for p in partitions((n,))]
    cm=cl=0
    difference=[]
    for shape in shapes_n:
        core=tuple(a for a in shape if a>1)
        c=any(contained(core,b) for b in [(14,),(7,3),(3,3,3)])
        l=any(contained(core,b) for b in [(14,),(7,3),(3,3,2)])
        assert not l or c
        cm+=c;cl+=l
        if c and not l:
            difference.append(shape)
    counts.append({'n':n,'shapes':len(shapes_n),'cm_shellable':cm,'cl':cl,'difference':difference})
assert [r['cm_shellable'] for r in counts]==[1,2,3,5,7,11,15,19,23,25]
results['classification_counts']=counts
(ROOT/'crosscheck.json').write_text(json.dumps(results,indent=2))
print(json.dumps(results),flush=True)
