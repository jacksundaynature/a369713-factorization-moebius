"""Greene-Kleitman: maximum k-antichain families a_k for all k, via min-cost
flow computing maximum k-chain families c_k (Greene's duality:
c_k = lam_1+..+lam_k, a_k = sum_i min(lam_i, k)).
Strongly Sperner <=> a_k = sum of k largest rank numbers for every k.

usage: python3 greene.py shape [shape ...]
"""
import heapq
import json
import sys
import time

from core import levels


def greene(L, up):
    # flatten
    off = [0]
    for lev in L:
        off.append(off[-1] + len(lev))
    N = off[-1]
    # nodes: s=0, t=1, in(x)=2+2x, out(x)=3+2x
    V = 2 + 2 * N
    s, t = 0, 1
    head = [[] for _ in range(V)]
    to, cap, cost = [], [], []
    INF = 1 << 40

    def add(u, v, c, w):
        head[u].append(len(to)); to.append(v); cap.append(c); cost.append(w)
        head[v].append(len(to)); to.append(u); cap.append(0); cost.append(-w)

    for x in range(N):
        add(s, 2 + 2 * x, INF, 0)
        add(2 + 2 * x, 3 + 2 * x, 1, -1)
        add(2 + 2 * x, 3 + 2 * x, INF, 0)
        add(3 + 2 * x, t, INF, 0)
    for k, ups in enumerate(up):
        for i, nb in enumerate(ups):
            x = off[k] + i
            for j in nb:
                y = off[k + 1] + j
                add(3 + 2 * x, 2 + 2 * y, INF, 0)
    # initial potentials: DAG shortest path from s in topological order
    pot = [0] * V
    order = [s]
    for x in range(N):  # off order is a linear extension (rank order)
        order += [2 + 2 * x, 3 + 2 * x]
    order.append(t)
    d = [INF] * V
    d[s] = 0
    for u in order:
        if d[u] == INF:
            continue
        for e in head[u]:
            if cap[e] > 0 and d[u] + cost[e] < d[to[e]]:
                d[to[e]] = d[u] + cost[e]
    pot = d
    c = []
    total = 0
    while total > -N:
        # Dijkstra with reduced costs
        dist = [INF] * V
        pe = [-1] * V
        dist[s] = 0
        pq = [(0, s)]
        while pq:
            du, u = heapq.heappop(pq)
            if du > dist[u]:
                continue
            pu = pot[u]
            for e in head[u]:
                if cap[e] > 0:
                    v = to[e]
                    nd = du + cost[e] + pu - pot[v]
                    if nd < dist[v]:
                        dist[v] = nd
                        pe[v] = e
                        heapq.heappush(pq, (nd, v))
        if dist[t] == INF:
            break
        for v in range(V):
            if dist[v] < INF:
                pot[v] += dist[v]
        # augment one unit (one more chain)
        v = t
        pathcost = 0
        while v != s:
            e = pe[v]
            cap[e] -= 1
            cap[e ^ 1] += 1
            pathcost += cost[e]
            v = to[e ^ 1]
        total += pathcost
        c.append(-total)
    lam = [c[0]] + [c[i] - c[i - 1] for i in range(1, len(c))]
    return c, lam


def strong_sperner(shape):
    L, up = levels(shape)
    W = [len(x) for x in L]
    c, lam = greene(L, up)
    width = len(lam)
    Ws = sorted(W, reverse=True)
    a = [sum(min(l, k) for l in lam) for k in range(1, len(W) + 1)]
    top = [sum(Ws[:k]) for k in range(1, len(W) + 1)]
    bad = [k for k in range(1, len(W) + 1) if a[k - 1] != top[k - 1]]
    return {"shape": shape, "size": sum(W), "width": a[0], "maxW": Ws[0],
            "chain_partition_shape": lam, "a_k": a, "topk": top,
            "strong_sperner": not bad, "fail_k": bad, "nchains": width}


if __name__ == "__main__":
    for s in sys.argv[1:]:
        t0 = time.time()
        r = strong_sperner([int(x) for x in s.split(",")])
        r["sec"] = round(time.time() - t0, 1)
        print(json.dumps(r), flush=True)
