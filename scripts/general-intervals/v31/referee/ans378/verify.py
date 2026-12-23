"""Independent finite checks from multiset packing and diagram definitions."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
import signal


def canon(xs):
    return tuple(sorted(xs))


@lru_cache(None)
def subs(g):
    c = Counter(g)
    vals = sorted(c)
    return tuple(canon(v for v, n in zip(vals, ns) for _ in range(n))
                 for ns in product(*(range(c[v] + 1) for v in vals)))


def minus(g, h):
    c = Counter(g)
    c.subtract(h)
    if min(c.values(), default=0) < 0:
        return None
    return canon(c.elements())


def content(f):
    return canon(x for g in f for x in g)


def overlap(g, h):
    return sum((Counter(g) & Counter(h)).values()) >= 2


@lru_cache(None)
def below_single(g):
    groups = sorted(h for h in subs(g) if len(h) >= 2)
    out = {()}

    def go(rem, start, f):
        for j in range(start, len(groups)):
            h = groups[j]
            rest = minus(rem, h)
            if rest is not None:
                ff = f + (h,)
                out.add(ff)
                go(rest, j, ff)
    go(g, 0, ())
    return frozenset(out)


def down(r):
    fs = {()}
    for g in r:
        fs = {canon(f + h) for f in fs for h in below_single(g)}
    return fs


@lru_cache(None)
def covers(f):
    out = set()
    for j, g in enumerate(f):
        rest = f[:j] + f[j+1:]
        for a in subs(g):
            if not a or len(a) == len(g):
                continue
            b = minus(g, a)
            out.add(canon(rest + tuple(h for h in (a, b) if len(h) > 1)))
    return frozenset(out)


class Diagram:
    def __init__(self, w, y):
        self.w, self.y = canon(w), canon(y)
        allgroups = subs(self.w)
        bysum = defaultdict(list)
        for g in allgroups:
            if g:
                bysum[sum(g)].append(g)

        @lru_cache(None)
        def realize(rem, sums):
            if not sums:
                return frozenset({()}) if not rem else frozenset()
            out = set()
            for g in bysum[sums[0]]:
                rest = minus(rem, g)
                if rest is not None:
                    out.update(canon((g,) + r) for r in realize(rest, sums[1:]))
            return frozenset(out)
        self.r = realize(self.w, self.y)
        assert self.r and all(len(g) > 1 for r in self.r for g in r)
        self.d = set().union(*(down(r) for r in self.r))
        self.m = set(g for f in self.d for g in f)
        assert all(sum(g) not in self.w for g in self.m)
        self.fib = defaultdict(list)
        for f in self.d:
            self.fib[(content(f), canon(sum(g) for g in f))].append(f)
        self.fs = sorted(self.d)
        self.index = {f: i for i, f in enumerate(self.fs)}
        self.labels = [('family', sum(len(g)-1 for g in f)) for f in self.fs]
        self.adj = [[set(), set(), set()] for _ in self.fs]
        for f in self.fs:
            i = self.index[f]
            for h in covers(f):
                j = self.index[h]
                self.adj[i][0].add(j)
                self.adj[j][1].add(i)
        for fib in self.fib.values():
            j = len(self.labels)
            self.labels.append(('fiber', len(fib)))
            self.adj.append([set(), set(), set()])
            for f in fib:
                i = self.index[f]
                self.adj[i][2].add(j)
                self.adj[j][2].add(i)


def isos(a, b):
    if len(a.labels) != len(b.labels):
        return []
    labels = sorted(set(a.labels + b.labels))
    ids = {v: i for i, v in enumerate(labels)}
    initial = ([ids[x] for x in a.labels], [ids[x] for x in b.labels])
    results = []

    def search(ca, cb):
        while True:
            if Counter(ca) != Counter(cb):
                return
            sigs = []
            for graph, colors in ((a, ca), (b, cb)):
                sigs.append([(colors[i],) + tuple(tuple(sorted(colors[j] for j in ns))
                                                  for ns in graph.adj[i])
                             for i in range(len(colors))])
            allsig = sorted(set(sigs[0] + sigs[1]))
            si = {s: i for i, s in enumerate(allsig)}
            na, nb = ([si[s] for s in ss] for ss in sigs)
            stable = len(set(na + nb)) == len(set(ca + cb))
            ca, cb = na, nb
            if stable:
                break
        if Counter(ca) != Counter(cb):
            return
        parts = defaultdict(list)
        for i, c in enumerate(ca):
            parts[c].append(i)
        amb = [(len(v), c) for c, v in parts.items() if len(v) > 1]
        if not amb:
            rev = {c: i for i, c in enumerate(cb)}
            p = {i: rev[c] for i, c in enumerate(ca)}
            assert all({p[j] for j in a.adj[i][t]} == b.adj[p[i]][t]
                       for i in p for t in range(3))
            results.append({f: b.fs[p[i]] for i, f in enumerate(a.fs)})
            return
        _, color = min(amb)
        i = parts[color][0]
        for j, c in enumerate(cb):
            if c == color:
                aa, bb = ca[:], cb[:]
                aa[i] = bb[j] = max(ca + cb) + 1
                search(aa, bb)
    search(*initial)
    return results


def restriction(f, unit):
    return tuple(g for g in f if any(minus(h, g) is not None for h in unit))


def units(a):
    candidates = set()
    for r in a.r:
        candidates.update(u for u in subs(r) if u)
    out = []
    for u in candidates:
        good = True
        for r in a.r:
            hits = [g for g in r if any(overlap(g, h) for h in u)]
            if hits and (minus(r, u) is None or
                         any(overlap(g, h) for g in minus(r, u) for h in u)):
                good = False
                break
        if not good:
            continue
        for fib in a.fib.values():
            if fib[0] in a.r:
                continue
            rs = {restriction(f, u) for f in fib}
            if len(rs) > 1 and not rs <= {(), u}:
                good = False
                break
        if good:
            out.append(u)
    return sorted(out)


def expand(f, x):
    out = []
    for g in f:
        if g in x:
            apex = Counter(g).most_common(1)[0][0]
            out.extend(((apex, apex), minus(g, (apex,))))
        else:
            out.append(g)
    return canon(out)


def lemma_checks(a, maps):
    counts = Counter()
    for alpha in maps:
        for r in a.r:
            for g in set(r):
                for aa in subs(g):
                    bb = minus(g, aa)
                    if len(aa) < 2 or len(bb) < 2 or aa > bb:
                        continue
                    tag = ('equal' if sum(aa) == sum(bb) else 'unequal',
                           'four_equal' if len(g) == 4 and len(set(g)) == 1 else 'other')
                    for h in down(r):
                        if g not in h:
                            continue
                        k = list(h)
                        k.remove(g)
                        f = canon(k + [aa, bb])
                        delta = len(alpha[f]) - len(alpha[h])
                        counts[tag + (delta,)] += 1
                        assert not (tag == ('equal', 'other') and delta != 1)
    return {str(k): v for k, v in sorted(counts.items())}


def run():
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError()))
    signal.alarm(58)
    w = [16]*4 + [27]*6 + [38]
    y = [54, 54, 75, 81]
    yy = [32, 54, 54, 59, 81]
    g = (16, 16, 16, 27)
    x = {(16,)*3, g}
    a, b = Diagram(w, y), Diagram(w + [16], yy)
    ab = isos(a, b)
    expected = {f: expand(f, x) for f in a.d}
    assert len(ab) == 1 and ab[0] == expected
    ua = units(a)
    print(json.dumps({'Q3': {'families': [len(a.d), len(b.d)], 'realizations': [len(a.r), len(b.r)],
                            'isos': len(ab), 'source_units': ua}}, default=list), flush=True)
    c = [1000]*4 + [1700]
    d = [1000]*5 + [1700]
    cy, dy = [5700], [2000, 4700]
    cc, dd = Diagram(c, cy), Diagram(d, dy)
    cd = isos(cc, dd)
    assert len(cd) == 1
    print(json.dumps({'second_factor': {'families': [len(cc.d), len(dd.d)], 'isos': len(cd),
                                       'top_image': cd[0][next(iter(cc.r))]}}), flush=True)
    aa, mid, bb = Diagram(w+c, y+cy), Diagram(w+[16]+c, yy+cy), Diagram(w+[16]+d, yy+dy)
    bigmaps = isos(aa, bb)
    bigunits = units(aa)
    print(json.dumps({'S4': {'families': [len(aa.d), len(mid.d), len(bb.d)],
                            'realizations': [len(aa.r), len(mid.r), len(bb.r)],
                            'isos': len(bigmaps), 'source_units': bigunits,
                            'image_second_top': bigmaps[0][(canon(c),)],
                            'image_g': bigmaps[0][(g,)]}}), flush=True)
    assert len(bigmaps) == 1
    assert not any(restriction((g,), u) for u in bigunits)
    # Verify the two intermediate maps by exhausting graph isomorphisms.
    left, right = isos(aa, mid), isos(mid, bb)
    assert len(left) == len(right) == 1
    print(json.dumps({'chain_isomorphisms': [len(left), len(right)]}), flush=True)
    print(json.dumps({'lemma_on_S4': lemma_checks(aa, bigmaps)}), flush=True)


if __name__ == '__main__':
    run()
