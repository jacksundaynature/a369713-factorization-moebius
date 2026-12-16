"""For every twin pair (p simple, q non-simple, same lower covers) in [0,x] for the pooled x, compare the
upper-cover sets: equal / |UC(p)| < |UC(q)| / |UC(p)| > |UC(q)| / same size but different.  Also records the
twin types (p, q up to colours)."""
import sys, pickle, time
sys.path.insert(0, '../REQ-257'); sys.path.insert(0, '../REQ-259'); sys.path.insert(0, '../REQ-263')
from lib import FastPos
from collections import Counter, defaultdict
t0 = time.time()
pool = {}
for fn in sys.argv[1:]:
    for s, key in pickle.load(open(fn, 'rb')): pool[key] = s
stat = Counter(); ex = defaultdict(list); types = Counter()
for key in pool:
    P = FastPos([tuple(b) for b in key])
    byLC = defaultdict(list)
    for i in range(P.n):
        if P.rank[i] >= 2: byLC[tuple(sorted(P.dn[i]))].append(i)
    for L, ids in byLC.items():
        if len(ids) < 2: continue
        assert len(ids) == 2, (key, [P.elems[i] for i in ids])
        a, b = ids
        if len(P.elems[a]) > len(P.elems[b]): a, b = b, a
        assert len(P.elems[a]) == 1 and len(P.elems[b]) >= 2, (key, P.elems[a], P.elems[b])
        ua, ub = set(P.up[a]), set(P.up[b])
        r = 'equal' if ua == ub else ('p<q' if len(ua) < len(ub) else ('p>q' if len(ua) > len(ub) else 'same size, different'))
        stat[r] += 1; types[(P.elems[a], P.elems[b])] += 0
        if len(ex[r]) < 8: ex[r].append((key, P.elems[a], P.elems[b], len(ua), len(ub)))
print('pool', len(pool), 'twin pairs', sum(stat.values()), dict(stat), '%.1fs' % (time.time() - t0))
for r in ex:
    print(r)
    for e in ex[r]: print('   ', e)
