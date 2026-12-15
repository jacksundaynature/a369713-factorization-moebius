import sys, time
sys.setrecursionlimit(10000)
from collections import Counter
from vlam import build, aut_order, find_iso, partitions_int

mode = sys.argv[1]


def parts_upto(n, k, maxp=None):
    """partitions of n into at most k parts"""
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    if k == 0:
        return
    for p in range(min(n, maxp), 0, -1):
        for r in parts_upto(n - p, k - 1, p):
            yield (p,) + r


def interval_elems(n, a, maxparts=None):
    """partitions of n refining (a, n-a): multiset unions alpha+beta"""
    S = set()
    ka = maxparts - 1 if maxparts else a
    for al in parts_upto(a, ka):
        kb = (maxparts - len(al)) if maxparts else n - a
        for be in parts_upto(n - a, kb):
            S.add(tuple(sorted(al + be, reverse=True)))
    return S


def p_k(n, k):
    return sum(1 for x in parts_upto(n, k) if len(x) == k)


if mode == "aut":
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        t = time.time()
        e, i, up, dn, rk = build((n,))
        print(n, "|V|=", len(e), "|Aut|=", aut_order(up, dn, rk), f"{time.time()-t:.1f}s", flush=True)

elif mode == "C":
    # corank <= 2 counts of [0,(a,n-a)] vs V_(n-1)
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        rhs = (1, p_k(n - 1, 2), p_k(n - 1, 3))
        eq = []
        for a in range(2, n // 2 + 1):
            S = interval_elems(n, a, 4)
            c = Counter(len(x) for x in S)
            lhs = (c[2], c[3], c[4])
            if lhs == rhs:
                eq.append(a)
        print(n, "a with corank<=2 counts equal to V_(n-1):", eq, flush=True)

elif mode == "full":
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    for n in range(lo, hi + 1):
        rhs = Counter(len(x) for x in parts_upto(n - 1, n - 1))
        rv = tuple(rhs[k] for k in range(1, n))
        for a in range(2, n // 2 + 1):
            S = interval_elems(n, a)
            c = Counter(len(x) for x in S)
            lv = tuple(c[k] for k in range(2, n + 1))
            if lv == rv:
                print("full rank vector equal:", (n, a), "rank vector", rv, flush=True)

elif mode == "iso":
    pairs = [tuple(map(int, s.split(","))) for s in sys.argv[2:]]
    for (n, a) in pairs:
        e, idx, up, dn, rk = build((n,))
        top = idx[tuple(sorted([(a,), (n - a,)]))]
        # down-set of top
        down_set = {top}
        stack = [top]
        while stack:
            v = stack.pop()
            for w in dn[v]:
                if w not in down_set:
                    down_set.add(w)
                    stack.append(w)
        L = sorted(down_set)
        m = {v: j for j, v in enumerate(L)}
        up1 = [[m[w] for w in up[v] if w in m] for v in L]
        dn1 = [[m[w] for w in dn[v]] for v in L]
        rk1 = [rk[v] for v in L]
        e2, i2, up2, dn2, rk2 = build((n - 1,))
        assert len(L) == len(e2)
        f = find_iso((up1, dn1), rk1, (up2, dn2), rk2)
        # positive control: [0,(n-1,1)] ~ V_(n-1)
        top0 = idx[tuple(sorted([(1,), (n - 1,)]))]
        ds = {top0}; st = [top0]
        while st:
            v = st.pop()
            for w in dn[v]:
                if w not in ds:
                    ds.add(w); st.append(w)
        L0 = sorted(ds); m0 = {v: j for j, v in enumerate(L0)}
        up0 = [[m0[w] for w in up[v] if w in m0] for v in L0]
        dn0 = [[m0[w] for w in dn[v]] for v in L0]
        f0 = find_iso((up0, dn0), [rk[v] for v in L0], (up2, dn2), rk2)
        print((n, a), "size", len(L), "iso to V_(n-1)?", f is not None,
              "| control [0,(n-1,1)] iso?", f0 is not None, flush=True)
