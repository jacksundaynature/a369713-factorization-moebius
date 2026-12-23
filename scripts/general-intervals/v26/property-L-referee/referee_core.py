"""Independent computation from set partitions, for the ten distinct blocks."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent
W = (3, 4, 9, 13, 20, 21, 22, 25, 26, 27)
Y = (44, 58, 68)
N = len(W)
FULL = (1 << N) - 1
SUM = [sum(W[i] for i in range(N) if m >> i & 1) for m in range(1 << N)]

def bits(m):
    return [i for i in range(N) if m >> i & 1]

def submasks(m):
    s = m
    while s:
        yield s
        s = (s - 1) & m

@lru_cache(None)
def partitions(m):
    if not m:
        return ((),)
    first = m & -m
    out = []
    for s in submasks(m):
        if s & first:
            for tail in partitions(m ^ s):
                out.append((s,) + tail)
    return tuple(out)

def find_realizations(rem=FULL, k=0):
    if k == len(Y):
        if not rem:
            yield ()
        return
    for s in submasks(rem):
        if SUM[s] == Y[k]:
            for tail in find_realizations(rem ^ s, k + 1):
                yield (s,) + tail

def families_below(r):
    choices = [tuple(tuple(s for s in p if bin(s).count('1') > 1) for p in partitions(t)) for t in r]
    return {tuple(sorted(s for part in choice for s in part)) for choice in product(*choices)}

def content(f):
    return sum(f)  # Disjoint masks within a family.

def q(f):
    return tuple(sorted([W[i] for i in bits(FULL ^ content(f))] + [SUM[t] for t in f]))

def vector(m):
    return [int(m >> i & 1) for i in range(N)]

def main():
    rs = sorted(find_realizations(), key=lambda r: tuple(tuple(W[i] for i in bits(t)) for t in r))
    fs = sorted(set().union(*(families_below(r) for r in rs)))
    fibres = defaultdict(list)
    for f in fs:
        fibres[q(f)].append(f)
    ms = sorted({g for f in fs for g in f})
    l_bad = [(z, f) for z, f in fibres.items() if len({content(a) for a in f}) > 1]
    forbidden = [(g, i) for g in ms for i, w in enumerate(W) if SUM[g] == w]
    relations = set()
    for fibre in fibres.values():
        for a in fibre:
            for b in fibre:
                if a == b:
                    continue
                for g in a:
                    for h in b:
                        if SUM[g] == SUM[h] and g != h:
                            relations.add(tuple(x-y for x, y in zip(vector(g), vector(h))))
    mat = sp.Matrix(sorted(relations))
    reduced, pivots = mat.rref()
    basis = [[int(a) if a.q == 1 else str(a) for a in row] for row in reduced.tolist() if any(row)]
    result = {
        'W': W, 'y': Y,
        'realizations': [[[W[i] for i in bits(t)] for t in r] for r in rs],
        'M': len(ms), 'D': len(fs), 'interval': len(fibres),
        'rank_numbers': [sum(len(z) == N-r for z in fibres) for r in range(8)],
        'fibre_histogram': dict(sorted(Counter(map(len, fibres.values())).items())),
        'L_failures': len(l_bad),
        'no_singletons_in_realizations': all(bin(t).count('1')>1 for r in rs for t in r),
        'sum_free_violations': [([W[j] for j in bits(g)], W[i]) for g, i in forbidden],
        'V_rank': len(pivots), 'V_rref_basis': basis,
        'forced_violations': [([W[j] for j in bits(g)], W[i]) for g, i in forbidden
                              if mat.col_join(sp.Matrix([[a-int(j==i) for j, a in enumerate(vector(g))]])).rank() == len(pivots)],
    }
    (ROOT / 'core_data.json').write_text(json.dumps({'rs': rs, 'fs': fs, 'ms': ms,
        'fibres': list(fibres.values()), 'relations': sorted(relations)}))
    (ROOT / 'core_result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))

if __name__ == '__main__':
    main()
