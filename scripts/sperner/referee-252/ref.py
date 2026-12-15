# Referee's independent recomputation for ANS-251 (no code shared with claude/REQ-251).
# Standard library only.
import sys, itertools
from collections import deque

def partitions_int(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for k in range(min(n, maxp), 0, -1):
        for r in partitions_int(n - k, k):
            yield (k,) + r

def build(shape):
    """V_shape: elements = sorted tuples of block vectors; levels by rank; covers by two-block merges."""
    d = len(shape)
    units = []
    for i, c in enumerate(shape):
        e = tuple(1 if j == i else 0 for j in range(d))
        units += [e] * c
    bottom = tuple(sorted(units))
    n = sum(shape)
    levels = [[bottom]]
    index = [{bottom: 0}]
    up = [[]]  # up[k][i] = list of indices in level k+1
    while len(levels[-1][0]) > 1:
        cur = levels[-1]
        nxt = {}
        nlist = []
        ups = []
        for p in cur:
            s = set()
            m = len(p)
            for i in range(m):
                for j in range(i + 1, m):
                    b = tuple(x + y for x, y in zip(p[i], p[j]))
                    q = list(p[:i]) + list(p[i+1:j]) + list(p[j+1:]) + [b]
                    q = tuple(sorted(q))
                    if q not in nxt:
                        nxt[q] = len(nlist); nlist.append(q)
                    s.add(nxt[q])
            ups.append(sorted(s))
        up[-1] = ups
        levels.append(nlist); index.append(nxt); up.append([])
    return levels, up

def leq(p, q):
    """p refines q: assign blocks of p to blocks of q (backtracking, capacity vectors)."""
    rem = [list(b) for b in q]
    blocks = sorted(p, key=lambda v: -sum(v))
    def rec(t):
        if t == len(blocks):
            return all(sum(r) == 0 for r in rem)
        b = blocks[t]; seen = set()
        for r in rem:
            key = tuple(r)
            if key in seen: continue
            seen.add(key)
            if all(x >= y for x, y in zip(r, b)):
                for i in range(len(b)): r[i] -= b[i]
                ok = rec(t + 1)
                for i in range(len(b)): r[i] += b[i]
                if ok: return True
        return False
    return rec(0)

def width_dilworth(levels, up):
    # global ids
    off = [0]
    for L in levels: off.append(off[-1] + len(L))
    N = off[-1]
    # strict up-sets via bitsets, top-down
    upset = [0] * N
    for k in range(len(levels) - 1, -1, -1):
        for i in range(len(levels[k])):
            g = off[k] + i
            b = 0
            if k + 1 < len(levels):
                for j in up[k][i]:
                    h = off[k + 1] + j
                    b |= (1 << h) | upset[h]
            upset[g] = b
    adj = []
    for g in range(N):
        b = upset[g]; lst = []
        while b:
            low = b & -b; lst.append(low.bit_length() - 1); b ^= low
        adj.append(lst)
    # Hopcroft-Karp
    INF = 1 << 60
    mL = [-1] * N; mR = [-1] * N
    def bfs():
        dist = [INF] * N; dq = deque()
        for u in range(N):
            if mL[u] == -1: dist[u] = 0; dq.append(u)
        found = False
        while dq:
            u = dq.popleft()
            for v in adj[u]:
                w = mR[v]
                if w == -1: found = True
                elif dist[w] == INF:
                    dist[w] = dist[u] + 1; dq.append(w)
        return found, dist
    msize = 0
    while True:
        found, dist = bfs()
        if not found: break
        it = [0] * N
        for s in range(N):
            if mL[s] != -1: continue
            stack = [s]; path = []
            while stack:
                u = stack[-1]
                if it[u] < len(adj[u]):
                    v = adj[u][it[u]]; it[u] += 1
                    w = mR[v]
                    if w == -1:
                        # augment along stack
                        path_nodes = stack
                        vv = v
                        for uu in reversed(path_nodes):
                            nv = mL[uu]; mL[uu] = vv; mR[vv] = uu; vv = nv
                        msize += 1; stack = []
                        break
                    elif dist[w] == dist[u] + 1:
                        stack.append(w)
                else:
                    dist[u] = INF; stack.pop()
    return N - msize

def nmp_pair(Wk, Wk1, upk):
    """Exact NMP test for ranks k,k+1 via max flow (Dinic). Returns (ok, certificate).
    ok=True: certificate = flow dict verified; ok=False: certificate = set A violating Hall-type inequality."""
    nL = Wk; nR = Wk1
    S = 0; T = 1 + nL + nR
    V = T + 1
    graph = [[] for _ in range(V)]  # edges: [to, cap, rev_index]
    def add(u, v, c):
        graph[u].append([v, c, len(graph[v])]); graph[v].append([u, 0, len(graph[u]) - 1])
    BIG = Wk * Wk1 + 1
    for x in range(nL): add(S, 1 + x, Wk1)
    for x in range(nL):
        for y in upk[x]: add(1 + x, 1 + nL + y, BIG)
    for y in range(nR): add(1 + nL + y, T, Wk)
    flow = 0
    while True:
        lvl = [-1] * V; lvl[S] = 0; dq = deque([S])
        while dq:
            u = dq.popleft()
            for v, c, _ in graph[u]:
                if c > 0 and lvl[v] < 0: lvl[v] = lvl[u] + 1; dq.append(v)
        if lvl[T] < 0: break
        it = [0] * V
        def dfs(u, f):
            if u == T: return f
            while it[u] < len(graph[u]):
                e = graph[u][it[u]]
                v, c, r = e
                if c > 0 and lvl[v] == lvl[u] + 1:
                    g = dfs(v, min(f, c))
                    if g:
                        e[1] -= g; graph[v][r][1] += g; return g
                it[u] += 1
            return 0
        while True:
            f = dfs(S, BIG * 10)
            if not f: break
            flow += f
    target = Wk * Wk1
    if flow == target:
        # verify certificate independently: edge flows
        fx = [0] * nL; fy = [0] * nR
        for x in range(nL):
            for v, c, r in graph[1 + x]:
                if 1 + nL <= v < T:
                    f = graph[v][r][1]  # reverse residual = flow
                    assert f >= 0
                    if f:
                        assert (v - 1 - nL) in upk[x]
                    fx[x] += f; fy[v - 1 - nL] += f
        assert all(a == Wk1 for a in fx) and all(b == Wk for b in fy)
        return True, None
    # min cut: lower vertices reachable from S in residual
    seen = [False] * V; seen[S] = True; dq = deque([S])
    while dq:
        u = dq.popleft()
        for v, c, _ in graph[u]:
            if c > 0 and not seen[v]: seen[v] = True; dq.append(v)
    A = [x for x in range(nL) if seen[1 + x]]
    NA = set()
    for x in A: NA.update(upk[x])
    assert len(A) * Wk1 > len(NA) * Wk, "cut certificate failed"
    return False, (A, len(NA))

def shapes_of_mass(n):
    return list(partitions_int(n))

def analyze(shape, do_width=True):
    levels, up = build(shape)
    W = [len(L) for L in levels]
    res = {"shape": shape, "W": W}
    if do_width:
        res["width"] = width_dilworth(levels, up)
    bad = []
    for k in range(len(W) - 1):
        ok, cert = nmp_pair(W[k], W[k + 1], up[k])
        if not ok:
            A, na = cert
            bad.append((k, len(A), na, [levels[k][i] for i in A][:6]))
    res["nmp_bad"] = bad
    return res, levels, up

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "mass":
        N = int(sys.argv[2])
        for n in range(1, N + 1):
            for sh in shapes_of_mass(n):
                r, levels, up = analyze(sh)
                mw = max(r["W"])
                print(n, sh, "W=", r["W"], "width=", r["width"], "maxW=", mw,
                      "SPERNER" if r["width"] == mw else "NOT-SPERNER",
                      "LYM" if not r["nmp_bad"] else "NOT-LYM ranks=%s" % [(b[0], b[1], b[2]) for b in r["nmp_bad"]],
                      flush=True)
    elif mode == "onecolour":
        N = int(sys.argv[2])
        for n in range(2, N + 1):
            r, levels, up = analyze((n,), do_width=(n <= 16))
            W = r["W"]
            # theorem-1 condition: divisor m>=2 of n with W_{n-m} < W_{n-m+1}
            t1 = [m for m in range(2, n + 1) if n % m == 0 and n - m + 1 < len(W) and W[n - m] < W[n - m + 1]]
            print(n, "W=", W, ("width=%d" % r["width"]) if "width" in r else "",
                  "LYM" if not r["nmp_bad"] else "NOT-LYM ranks=%s" % [b[0] for b in r["nmp_bad"]],
                  "thm1_m=", t1, "MATCH" if (bool(t1) == bool(r["nmp_bad"])) else "MISMATCH", flush=True)
    elif mode == "witness":
        # check witnesses by brute force with leq() (independent of merge generation for the order)
        for sh, x in [((10,), ((2,),) * 5), ((4, 2), ((0, 2), (1, 0), (1, 0), (1, 0), (1, 0))),
                      ((4, 1, 1), ((0, 1, 1),) + ((1, 0, 0),) * 4)]:
            levels, up = build(sh)
            x = tuple(sorted(x))
            k = [i for i, L in enumerate(levels) if x in L][0]
            covers = [q for q in levels[k + 1] if leq(x, q)]
            print(sh, "x=", x, "rank", k, "W_k", len(levels[k]), "W_k+1", len(levels[k + 1]),
                  "covers(by leq)", len(covers), covers,
                  "violates" if len(covers) * len(levels[k]) < len(levels[k + 1]) else "no")
