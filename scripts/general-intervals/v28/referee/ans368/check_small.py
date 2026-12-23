"""Exhaustive bounded check of K.1, including multiplicities and all block counts."""
from check_core import *
from itertools import combinations_with_replacement
import json, time

start = time.monotonic()
stats = Counter()
def decompositions(v):
    if not v:
        yield ()
        return
    for b in subs(v):
        if not b or v[0] not in b:
            continue
        for rest in decompositions(minus(v, b)):
            if any(overlap(c, e) for c in b for a in rest for e in a):
                continue
            yield (b,) + rest

for n in range(2, 9):
    for w in combinations_with_replacement(range(1, 5), n):
        by_y = defaultdict(list)
        for r in partitions(w):
            by_y[tuple(sorted(map(sum, r)))].append(r)
        for y, rr in by_y.items():
            mm = {g for r in rr for c in r for g in subs(c) if len(g) >= 2}
            if any(sum(g) in w for g in mm):
                continue
            p = Pair(w, y, rr)
            stats['pairs'] += 1
            stats['multiple_realization_pairs'] += len(rr) > 1
            for v in p.candidates():
                if not p.u1(v):
                    continue
                stats['U1_candidates'] += 1
                qualifying = []
                for blocks in decompositions(v):
                    if all(p.u2(b) or len(b[0]) == 2 and len(set(b)) == 1 for b in blocks):
                        qualifying.append(blocks)
                if not qualifying:
                    continue
                stats['K1_candidates'] += 1
                stats['K1_multiple_blocks'] += any(len(bs) > 1 for bs in qualifying)
                stats['K1_at_least_three_blocks'] += any(len(bs) > 2 for bs in qualifying)
                stats['K1_repeated_pair_block'] += any(
                    len(b) > 1 and len(b[0]) == 2 and len(set(b)) == 1
                    for bs in qualifying for b in bs)
                stats['K1_not_common'] += not all(inside(v, r) for r in rr)
                assert p.u2(v), (w, y, v, qualifying)
        if time.monotonic() - start > 50:
            raise RuntimeError('Time cap reached before the stated exhaustive bound')
    stats['max_completed_n'] = n

out = {'range': {'values': [1, 4], 'multiset_size': [2, 8]},
       'stats': dict(stats), 'seconds': time.monotonic() - start, 'failures': 0}
with open('check_small_results.json', 'w') as f:
    json.dump(out, f, indent=2)
print(json.dumps(out, indent=2))
