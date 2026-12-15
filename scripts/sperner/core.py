"""REQ-251: Sperner-type properties of V_lambda (multiset partitions under refinement).

Standard library only.  Elements of V_lambda are multiset partitions of the
multiset with multiplicities lambda; a block is encoded as an integer in mixed
radix (base lambda_i+1), so merging two blocks is integer addition (no carry).
A partition is a sorted tuple of block codes.  Rank = n - (#blocks).
Covers of V_lambda are exactly the merges of two blocks.
"""
from collections import deque
import sys

sys.setrecursionlimit(10000)


def radix(shape):
    w, m = [], 1
    for a in shape:
        w.append(m)
        m *= a + 1
    return w


def levels(shape, cap=None):
    """Return list L where L[k] is the list of elements of rank k, and
    up[k][i] = sorted list of indices in L[k+1] covering L[k][i].
    Returns None if the total size exceeds cap."""
    w = radix(shape)
    bottom = []
    for i, a in enumerate(shape):
        bottom += [w[i]] * a
    bottom = tuple(sorted(bottom))
    L = [[bottom]]
    up = []
    total = 1
    while len(L[-1][0]) > 1:
        idx = {}
        nxt = []
        ups = []
        for p in L[-1]:
            m = len(p)
            s = set()
            seen = set()
            for i in range(m):
                for j in range(i + 1, m):
                    pair = (p[i], p[j])
                    if pair in seen:
                        continue
                    seen.add(pair)
                    q = list(p[:i] + p[i + 1:j] + p[j + 1:])
                    v = p[i] + p[j]
                    # insert v keeping sorted
                    lo, hi = 0, len(q)
                    while lo < hi:
                        mid = (lo + hi) // 2
                        if q[mid] < v:
                            lo = mid + 1
                        else:
                            hi = mid
                    q.insert(lo, v)
                    q = tuple(q)
                    t = idx.get(q)
                    if t is None:
                        t = len(nxt)
                        idx[q] = t
                        nxt.append(q)
                    s.add(t)
            ups.append(sorted(s))
        total += len(nxt)
        if cap is not None and total > cap:
            return None
        L.append(nxt)
        up.append(ups)
    return L, up


def invert(adj, nright):
    down = [[] for _ in range(nright)]
    for i, nb in enumerate(adj):
        for j in nb:
            down[j].append(i)
    return down


def hopcroft_karp(adj, nleft, nright):
    """Maximum matching in bipartite graph left->right. Returns (size, matchL)."""
    INF = float("inf")
    matchL = [-1] * nleft
    matchR = [-1] * nright
    # greedy start
    for u in range(nleft):
        for v in adj[u]:
            if matchR[v] == -1:
                matchL[u] = v
                matchR[v] = u
                break
    while True:
        dist = [INF] * nleft
        dq = deque()
        for u in range(nleft):
            if matchL[u] == -1:
                dist[u] = 0
                dq.append(u)
        found = False
        while dq:
            u = dq.popleft()
            for v in adj[u]:
                w = matchR[v]
                if w == -1:
                    found = True
                elif dist[w] == INF:
                    dist[w] = dist[u] + 1
                    dq.append(w)
        if not found:
            break
        # iterative DFS
        it = [0] * nleft
        for s in range(nleft):
            if matchL[s] != -1:
                continue
            stack = [s]
            path_found = False
            while stack:
                u = stack[-1]
                if it[u] < len(adj[u]):
                    v = adj[u][it[u]]
                    it[u] += 1
                    w = matchR[v]
                    if w == -1:
                        # augment along stack
                        # reconstruct: each stack element u_k matched to adj[u_k][it[u_k]-1]
                        for x in reversed(stack):
                            vv = adj[x][it[x] - 1]
                            nxtw = matchL[x]
                            matchL[x] = vv
                            matchR[vv] = x
                        path_found = True
                        break
                    elif dist[w] == dist[u] + 1:
                        stack.append(w)
                else:
                    dist[u] = INF
                    stack.pop()
            if path_found:
                for x in stack:
                    dist[x] = INF  # vertex used in this phase
        # loop
    size = sum(1 for x in matchL if x != -1)
    return size, matchL


def max_matching_size(adj, nleft, nright):
    return hopcroft_karp(adj, nleft, nright)[0]


def dinic_nmp(adj, a, b):
    """Normalized matching between lower level (size a, adj to upper) and
    upper level (size b): exists iff max flow = a*b in network
    s->u (cap b), u->v (cap inf), v->t (cap a)."""
    # nodes: s=0, lower 1..a, upper a+1..a+b, t=a+b+1
    n = a + b + 2
    s, t = 0, a + b + 1
    head = [[] for _ in range(n)]
    to, cap = [], []

    def add(u, v, c):
        head[u].append(len(to)); to.append(v); cap.append(c)
        head[v].append(len(to)); to.append(u); cap.append(0)

    BIG = a * b + 1
    for u in range(a):
        add(s, 1 + u, b)
    for u in range(a):
        for v in adj[u]:
            add(1 + u, 1 + a + v, BIG)
    for v in range(b):
        add(1 + a + v, t, a)
    flow = 0
    target = a * b
    while True:
        level = [-1] * n
        level[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for e in head[u]:
                if cap[e] > 0 and level[to[e]] < 0:
                    level[to[e]] = level[u] + 1
                    dq.append(to[e])
        if level[t] < 0:
            break
        it = [0] * n
        while True:
            # iterative DFS for one blocking path with bottleneck
            stack = [s]
            edges = []
            while stack:
                u = stack[-1]
                if u == t:
                    break
                advanced = False
                while it[u] < len(head[u]):
                    e = head[u][it[u]]
                    v = to[e]
                    if cap[e] > 0 and level[v] == level[u] + 1:
                        stack.append(v)
                        edges.append(e)
                        advanced = True
                        break
                    it[u] += 1
                if not advanced:
                    stack.pop()
                    if edges:
                        edges.pop()
                    if stack:
                        it[stack[-1]] += 1
            if not stack:
                break
            f = min(cap[e] for e in edges)
            for e in edges:
                cap[e] -= f
                cap[e ^ 1] += f
            flow += f
    return flow == target, flow, target
