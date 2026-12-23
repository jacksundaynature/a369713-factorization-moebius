"""Independent local-map search; exact necessary top-sum equations."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import json
import sympy as sp
from referee_core import bits, submasks, vector
ROOT=Path(__file__).resolve().parent
def m(*a): return sum(1<<i for i in a)
SRC=((m(2,3,6),m(0,1,7,8),m(4,5,9)),
     (m(0,4,5),m(2,6,9),m(1,3,7,8)),
     (m(1,3,9),m(0,2,5,7),m(4,6,8)),
     (m(1,3,9),m(0,2,4,8),m(5,6,7)))
DATA=json.loads((ROOT/'core_data.json').read_text())
assert set(SRC)=={tuple(r) for r in DATA['rs']}

def local_maps(target, injective=True, initial_swaps=(False,False)):
    perm=list(range(10))
    for swap,(i,j) in zip(initial_swaps,((2,6),(4,5))):
        if swap: perm[i],perm[j]=perm[j],perm[i]
    assigned={g:sum(1<<perm[i] for i in bits(g)) for t in SRC[0] for g in submasks(t) if len(bits(g))>=2}
    inverse={h:g for g,h in assigned.items()}
    steps=[(t,u) for r,s in zip(SRC[1:],target[1:]) for t,u in zip(r,s)]
    def visit(k):
        if k==len(steps):
            assert len(assigned)==len(DATA['ms'])
            yield assigned.copy()
            return
        t,u=steps[k]
        if t in assigned:
            if assigned[t]==u: yield from visit(k+1)
            return
        for ub in permutations(bits(u)):
            phi=dict(zip(bits(t),ub))
            pairs=[(g,sum(1<<phi[i] for i in bits(g))) for g in submasks(t) if len(bits(g))>=2]
            if any((g in assigned and assigned[g]!=h) or (injective and h in inverse and inverse[h]!=g) for g,h in pairs): continue
            added=[(g,h) for g,h in pairs if g not in assigned]
            for g,h in added:
                assigned[g]=h
                if injective: inverse[h]=g
            yield from visit(k+1)
            for g,h in added:
                del assigned[g]
                if injective: del inverse[h]
    yield from visit(0)

def equal_contents(phi):
    def content(f): return tuple(sum((phi[g]>>i)&1 for g in f) for i in range(10))
    return all(len({content(f) for f in fibre})==1 for fibre in DATA['fibres'])

def obstruction(target,phi):
    forbidden=[]
    for i in range(10):
        for j in range(i): forbidden.append(('equal_values',tuple(int(k==i)-int(k==j) for k in range(10)),[i,j]))
    for g in sorted(set(phi.values())):
        for i in range(10): forbidden.append(('not_sum_free',tuple(a-int(k==i) for k,a in enumerate(vector(g))),[g,i]))
    counts=Counter(); failures=[]; certs=[]
    for perms in product(permutations(range(3)),repeat=3):
        rows=[[a-b for a,b in zip(vector(target[0][i]),vector(target[k+1][p[i]]))] for k,p in enumerate(perms) for i in range(3)]
        # A rational nullspace annihilates exactly the rational row space.
        null=sp.Matrix(rows).nullspace()
        witness=next(((kind,v,detail) for kind,v,detail in forbidden if all(sum(x*y for x,y in zip(v,b))==0 for b in null)),None)
        if witness is None: failures.append(perms)
        else:
            counts[witness[0]]+=1
            certs.append({'permutations':perms,'kind':witness[0],'vector':witness[1],'detail':witness[2]})
    return dict(counts),failures,certs

def main():
    total=bad=good=0; cases=[]
    for line in (ROOT/'structural_survivors.txt').read_text().splitlines():
        ns=list(map(int,line.split())); assert ns[:10]==list(range(10))
        target=(SRC[0],)+tuple(tuple(ns[10+3*k:13+3*k]) for k in range(3))
        maps=[phi for swaps in product((False,True),repeat=2)
              for phi in local_maps(target,initial_swaps=swaps)]; hits=0
        for phi in maps:
            total+=1
            if equal_contents(phi):
                good+=1; hits+=1; cases.append((target,phi))
            else: bad+=1
        print('target',target[1:],'maps',len(maps),'content_consistent',hits)
    print('total_maps',total,'content_rejected',bad,'content_survivors',good,flush=True)
    results=[]
    for k,(target,phi) in enumerate(cases):
        counts,failures,certs=obstruction(target,phi)
        print('survivor',k,'top_matchings',counts,'not_excluded',len(failures),flush=True)
        results.append({'target':target,'map':phi,'counts':counts,'failures':failures,'certificates':certs})
    (ROOT/'gluing_result.json').write_text(json.dumps({'maps':total,'content_rejected':bad,'content_survivors':good,'survivors':results},indent=2)+'\n')
if __name__=='__main__': main()
