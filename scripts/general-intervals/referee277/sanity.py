# sanity check of gluing.py: count local gluings of known examples to themselves
import itertools
from census import analyse, set_partitions
from gluing import is_gluing
pc = {n: list(set_partitions(list(range(n)))) for n in range(2, 7)}
for W, y, expect in [((3,4,4,4,5),(8,12),2), ((1,1,3,3,5),(6,7),2), ((11,12,13,14,15,16),(25,27,29),72), ((1,2,3,4,6),(5,11),8)]:
    W = tuple((v,) for v in W); y = tuple((v,) for v in y)
    reals, M, elems, fams = analyse(W, y, 1, pc)
    d = (M, set(reals), fams); Ms = sorted(M, key=len); cnt = 0
    by = {}
    for g in M: by.setdefault(len(g), []).append(g)
    ks = sorted(by)
    for perms in itertools.product(*[itertools.permutations(by[k]) for k in ks]):
        psi = {}
        for k, p in zip(ks, perms): psi.update(dict(zip(by[k], p)))
        cnt += is_gluing(psi, d, d, 1)
    print(W, y, 'self-gluings', cnt, 'expected', expect)
