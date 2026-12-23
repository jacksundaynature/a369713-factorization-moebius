"""Definition-based referee checks, independent of the author's programs."""
import sys
sys.dont_write_bytecode = True
import importlib.util
import itertools as it
import json
import time
from pathlib import Path

spec = importlib.util.spec_from_file_location('definitions', '../../../v29/referee/ans372/check.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)

def u1(P, U):
    return all((c.inside(U, R) and not any(c.overlap(E, C) for E in U for C in c.sub(R, U)))
               or not any(c.overlap(E, C) for E in U for C in R) for R in P.R)

def restrictions(P, f, U):
    return c.canon(g for g in f if any(c.inside(g, E) for E in U))

def closures(X, Y, psi):
    left = {(0,g):set() for g in X}
    adj = dict(left, **{})
    adj.update({(1,h):set() for h in Y})
    for g in X:
        for h in Y:
            if set(psi[p] for p in c.expansion(g)) & set(c.expansion(h)):
                adj[0,g].add((1,h)); adj[1,h].add((0,g))
    EX = {p for g in X for p in c.expansion(g)}
    EY = {p for h in Y for p in c.expansion(h)}
    ip = {v:k for k,v in psi.items()}
    unseen = set(adj); result = []
    while unseen:
        todo = [unseen.pop()]; K = set(todo)
        while todo:
            v = todo.pop()
            for w in adj[v] & unseen:
                unseen.remove(w); K.add(w); todo.append(w)
        G = [g for s,g in K if s == 0]; H = [h for s,h in K if s == 1]
        U = c.canon(G + [ip[p] for h in H for p in c.expansion(h) if ip[p] not in EX])
        V = c.canon(H + [psi[p] for g in G for p in c.expansion(g) if psi[p] not in EY])
        edges = sum(len(adj[v]) for v in K)//2
        result.append((U,V,len(G),len(H),edges))
    return result

def exhaustive_bprime(A, B, a, SA, SB):
    """Enumerate all compatible systems; do not choose units greedily."""
    candidates = [(U,a[U]) for U in SA.units if a[U] in SB.units and
                  all(restrictions(B,a[f],a[U]) == a[restrictions(A,f,U)] for f in A.D)]
    def formula(units):
        insideU = lambda g, side: any(c.inside(g,E) for uv in units for E in uv[side])
        MA = {g for g in A.M if not insideU(g,0)}
        MB = {g for g in B.M if not insideU(g,1)}
        if any(len(a[(g,)]) != 1 for g in MA): return False
        psi = {g:a[(g,)][0] for g in MA}
        if set(psi.values()) != MB or len(psi) != len(MB): return False
        for g in MA:
            lhs = {c.canon(psi[p] for p in f) for f in c.partitions(g) if all(p in MA for p in f)}
            rhs = {f for f in c.partitions(psi[g]) if all(p in MB for p in f)}
            if lhs != rhs: return False
        for f in A.D:
            image = [psi[g] for g in f if g in MA]
            image += [g for U,V in units for g in a[restrictions(A,f,U)]]
            if c.canon(image) != a[f]: return False
        return True
    def rec(i, selected):
        if formula(selected): return selected
        for j in range(i,len(candidates)):
            U,V = candidates[j]
            if any(c.overlap(E,F) for Z,W in selected for C,D in ((U,Z),(V,W)) for E in C for F in D):
                continue
            answer = rec(j+1,selected+[(U,V)])
            if answer is not None: return answer
        return None
    return rec(0,[])

def specified(P, X, swaps):
    psi = {g:swaps.get(g,g) for g in P.M-X}
    inv = {c.expand(f,X):f for f in P.D}
    a = {f:inv[c.canon(psi[g] for g in c.expand(f,X))] for f in P.D}
    assert set(a.values()) == P.D
    assert all(P.order[f,h] == P.order[a[f],a[h]] and
               (P.sig[f] == P.sig[h]) == (P.sig[a[f]] == P.sig[a[h]]) for f in P.D for h in P.D)
    assert c.nstar(P,P,a)[:3] == (X,X,psi)
    return a

start = time.monotonic()
out = {'examples':[], 'samples':[]}
cases = [
    ('P1', (2,2,2,7,7,12), (16,16), {(2,2,12),(2,7,7)}, {(2,2):(2,7),(2,7):(2,2)}),
    ('ANS374', (1,1,1,3,3,5), (7,7), {(1,1,5),(1,3,3)}, {(1,1):(1,3),(1,3):(1,1)}),
    ('P4', (5,5,7,7,7,9,9,11), (18,21,21), {(5,5,11)}, {(5,11):(9,9),(9,9):(5,11)}),
    ('positive_edge', (3,7,12,12,12,12,13), (19,25,27), {(3,12,12)}, {(3,12):(12,13),(12,13):(3,12)}),
    ('positive_cycle', (1,1,5,5,5,12), (7,22), {(1,1,5),(5,5,12)}, {(1,1):(5,5),(5,5):(1,1)}),
]
models = []
for label,W,y,X,swaps in cases:
    P = c.Model(W,y); X = frozenset(X); a = specified(P,X,swaps)
    S = c.System(P,frozenset()); blocks = closures(*c.nstar(P,P,a)[:3])
    cert = exhaustive_bprime(P,P,a,S,S)
    if label in ('P1','ANS374','P4'): assert cert is None
    else: assert cert is not None
    if label == 'P4':
        f = c.canon(((5,11),(7,7,7),(9,9)))
        h = c.canon(((5,7,9),(7,9),(7,11)))
        assert P.sig[f] == P.sig[h] and f not in P.R and h not in P.R
        assert restrictions(P,f,blocks[0][0]) == c.canon(((5,11),(9,9)))
        assert restrictions(P,h,blocks[0][0]) == ()
    out['examples'].append({'label':label,'groups':len(P.M),'families':len(P.D),
        'realizations':sorted(P.R),'ordered_pairs':len(P.D)**2,'units':S.units,
        'blocks':[(U,V,n,m,e,S.unit(U)) for U,V,n,m,e in blocks],
        'single_Bprime':cert is not None})
    models.append((label,P,S))

# Every nonempty submultiset of every unit is tested directly when it has (U1).
subunit_checks = 0
for label,P,S in models:
    for V in S.units:
        for U in set(c.canon(t) for k in range(1,len(V)+1) for t in it.combinations(V,k)):
            if u1(P,U): assert S.unit(U); subunit_checks += 1
out['nonempty_subunit_checks'] = subunit_checks
P = c.Model((1,1),(2,)); S = c.System(P,frozenset())
assert ((1,1),) in S.units and u1(P,())
out['empty_submultiset'] = {'U1':True,'unit_by_definition':False}

# Two isolated T3a vertices, including multiplicity-two unmatched pair blocks.
A = c.Model((2,2,2,101,101,101,101,103,107),(6,202,202,210))
B = c.Model((5,5,5,5,7,7,201,201,201),(10,10,14,603))
X,Y = frozenset({(2,2,2)}),frozenset({(201,201,201)})
psi = {(2,2):(5,5),(101,101):(201,201),(103,107):(7,7)}
decode = {c.expand(f,Y):f for f in B.D}
a = {f:decode[c.canon(psi[g] for g in c.expand(f,X))] for f in A.D}
assert c.nstar(A,B,a)[:3] == (X,Y,psi)
assert all(A.order[f,h] == B.order[a[f],a[h]] and
           (A.sig[f] == A.sig[h]) == (B.sig[a[f]] == B.sig[a[h]]) for f in A.D for h in A.D)
SA,SB = c.System(A,frozenset()),c.System(B,frozenset())
blocks = closures(X,Y,psi)
for U,V,n,m,e in blocks:
    assert e == 0 and u1(A,U) and u1(B,V) and SA.unit(U) and SB.unit(V) and a[U] == V
    assert all(restrictions(B,a[f],V) == a[restrictions(A,f,U)] for f in A.D)
assert exhaustive_bprime(A,B,a,SA,SB) is not None
out['T3a_isolated_test'] = {'families':[len(A.D),len(B.D)],'ordered_pairs':len(A.D)**2,
    'blocks':blocks,'single_Bprime':True}

# All automorphisms for these five fixed presentations: no isomorphism cap.
for label,P,S in models:
    autos = c.maps(P,P); counts = c.Counter(); graphcounts = c.Counter()
    for a in autos:
        d = c.nstar(P,P,a)
        if d is None or any(c.shape(g) not in ('T2','T3a') for g in d[0]|d[1]): continue
        X,Y,psi,Q = d
        star = all(C == g or not c.overlap(C,g) for g in X|Y for R in P.R for C in R)
        blocks = closures(X,Y,psi)
        pred = star and all(S.unit(U) for U,V,n,m,e in blocks)
        cert = exhaustive_bprime(P,P,a,S,S)
        assert pred == (cert is not None)
        counts['Nstar'] += 1; counts['Bprime'] += cert is not None
        counts['both_nonempty'] += bool(X and Y)
        if star:
            for U,V,n,m,e in blocks:
                assert u1(P,U) and u1(P,V)
                assert a[U] == V and S.unit(U) == S.unit(V)
                assert all(restrictions(P,a[f],V) == a[restrictions(P,f,U)] for f in P.D)
                assert max(n,m) < 1 or e <= n+m
                if e == 0: assert S.unit(U)
                graphcounts[str((n,m,e,S.unit(U)))] += 1
    out['samples'].append({'label':label,'automorphisms':len(autos),'counts':dict(counts),
                           'component_counts':dict(graphcounts)})
out['elapsed_seconds'] = time.monotonic()-start
Path('check_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
