"""Exact recursive atom ordering search, with checkable positive certificates.

A state (x,F) asks for an RAO of [x,top] with the specified atoms first.
Within a state, failed prefix SETS are memoized: their order is irrelevant.
The order is constructed independently by binary merges of vector blocks.
"""
import argparse
import json
import resource
import signal
import time
from functools import lru_cache


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


def build(shape):
    initial = tuple(sorted(tuple(int(i == j) for i in range(len(shape)))
                           for j, count in enumerate(shape) for _ in range(count)))
    seen = {initial}
    todo = [initial]
    edges = {}
    while todo:
        p = todo.pop()
        nxt = set()
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                q = tuple(sorted(p[:i] + p[i+1:j] + p[j+1:] +
                                 (tuple(a+b for a,b in zip(p[i],p[j])),)))
                nxt.add(q)
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
        edges[p] = nxt
    p = sorted(seen, key=lambda p: (-len(p), p))
    ids = {v:i for i,v in enumerate(p)}
    covers = [sorted(ids[q] for q in edges[v]) for v in p]
    up = [1 << i for i in range(len(p))]
    for i in range(len(p)-1, -1, -1):
        for a in covers[i]:
            up[i] |= up[a]
    return p, covers, up


def dual_data(p, covers, up):
    n = len(p)
    dc = [[] for _ in p]
    for i, cc in enumerate(covers):
        for j in cc:
            dc[n-1-j].append(n-1-i)
    du = [1 << i for i in range(n)]
    for i in range(n-1, -1, -1):
        dc[i].sort()
        for a in dc[i]:
            du[i] |= du[a]
    return list(reversed(p)), dc, du


class Search:
    def __init__(self, covers, up, greedy=False):
        self.covers = covers
        self.up = up
        self.cm = [sum(1 << a for a in cc) for cc in covers]
        self.memo = {}
        self.failed_prefixes = {}
        self.attempts = self.prefixes = self.backtracks = 0
        self.greedy = greedy

    def solve(self, x, required=0):
        key = (x, required)
        if key in self.memo:
            return self.memo[key]
        assert not required & ~self.cm[x]
        atoms = self.covers[x]
        dead = set()

        def dfs(earlier, order, earlier_up):
            self.prefixes += 1
            if self.prefixes % 1024 == 0 and resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 3_500_000_000:
                raise MemoryError('RSS guard')
            if earlier == self.cm[x]:
                return order
            if earlier in dead:
                return None
            left = self.cm[x] & ~earlier
            if required & left:
                left &= required
            for a in bits(left):
                self.attempts += 1
                old = self.cm[a] & earlier_up
                witnessed = 0
                for z in bits(old):
                    witnessed |= self.up[z]
                if (self.up[a] & earlier_up) & ~witnessed:
                    continue
                child = self.solve(a, old)
                if child is None:
                    continue
                ans = dfs(earlier | (1 << a), order + [a], earlier_up | self.up[a])
                if ans is not None:
                    return ans
                self.backtracks += 1
                if self.greedy:
                    break
            dead.add(earlier)
            return None

        ans = dfs(0, [], 0)
        self.memo[key] = ans
        if ans is None:
            self.failed_prefixes[key] = sorted(dead)
        return ans

    def certificate(self, root=0):
        records = {}
        def rec(x, required):
            key = f'{x}:{required}'
            if key in records:
                return
            order = self.memo[(x,required)]
            assert order is not None
            records[key] = {'x':x, 'first':list(bits(required)), 'order':order}
            earlier_up = 0
            for a in order:
                rec(a, self.cm[a] & earlier_up)
                earlier_up |= self.up[a]
        rec(root,0)
        return list(records.values())


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('shape', help='comma-separated multiplicities')
    ap.add_argument('--dual', action='store_true')
    ap.add_argument('--greedy', action='store_true')
    ap.add_argument('--seconds', type=int, default=600)
    args = ap.parse_args()
    signal.signal(signal.SIGALRM, lambda *a: (_ for _ in ()).throw(TimeoutError()))
    signal.alarm(args.seconds)
    # macOS rejected RLIMIT_AS; use the periodic RSS guard in the search.
    shape = tuple(map(int,args.shape.split(',')))
    start = time.monotonic()
    p, covers, up = build(shape)
    if args.dual:
        p, covers, up = dual_data(p,covers,up)
    search = Search(covers,up,args.greedy)
    status = 'unknown'
    try:
        result = search.solve(0)
        status = 'yes' if result is not None else ('heuristic_failed' if args.greedy else 'no')
    except TimeoutError:
        status = 'timeout'
    record = {'shape':shape,'dual':args.dual,'greedy':args.greedy,'status':status,
              'elements':len(p),'strict_intervals':sum(bin(m).count('1')-1 for m in up),
              'states':len(search.memo),'failed_states':sum(v is None for v in search.memo.values()),
              'attempts':search.attempts,'prefixes':search.prefixes,'backtracks':search.backtracks,
              'seconds':time.monotonic()-start,'peak_rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    if status == 'yes':
        record['partitions'] = p
        record['certificate'] = search.certificate()
    elif status == 'no':
        record['partitions'] = p
        record['negative_certificate'] = [
            {'x':x,'first':list(bits(req)),
             'dead_prefixes':[list(bits(m)) for m in dead]}
            for (x,req),dead in search.failed_prefixes.items()]
    name = 'rao_' + '_'.join(map(str,shape)) + ('_dual' if args.dual else '')
    if args.greedy:
        name += '_greedy'
    with open(name+'.json','w') as f:
        json.dump(record,f,separators=(',',':'))
    print(json.dumps({k:v for k,v in record.items() if k not in ['partitions','certificate','negative_certificate']},indent=2),flush=True)
    if status == 'yes':
        print('certificate_records',len(record['certificate']),flush=True)


if __name__ == '__main__':
    main()
