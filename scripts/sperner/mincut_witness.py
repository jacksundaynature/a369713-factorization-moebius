"""Extract an NMP-violating set A (rank k) from a min cut: A minimal-ish set with
W_k*|N(A)| < W_{k+1}*|A|.  usage: python3 mincut_witness.py shape k"""
import sys
from collections import deque
from core import levels, dinic_nmp
import core

def witness(shape, k, side="up"):
    L, up = levels(shape)
    a, b = len(L[k]), len(L[k+1])
    adj = up[k]
    if side == "down":
        from core import invert
        adj = invert(up[k], b); a, b = b, a
    # rerun flow keeping residual: reimplement small Edmonds-Karp-free via core's structure
    n = a + b + 2; s, t = 0, a + b + 1
    head = [[] for _ in range(n)]; to = []; cap = []
    def add(u, v, c):
        head[u].append(len(to)); to.append(v); cap.append(c)
        head[v].append(len(to)); to.append(u); cap.append(0)
    for u in range(a): add(s, 1+u, b)
    for u in range(a):
        for v in adj[u]: add(1+u, 1+a+v, a*b+1)
    for v in range(b): add(1+a+v, t, a)
    while True:
        lvl = [-1]*n; lvl[s] = 0; dq = deque([s])
        while dq:
            u = dq.popleft()
            for e in head[u]:
                if cap[e] > 0 and lvl[to[e]] < 0: lvl[to[e]] = lvl[u]+1; dq.append(to[e])
        if lvl[t] < 0: break
        it = [0]*n
        def dfs(u, f):
            if u == t: return f
            while it[u] < len(head[u]):
                e = head[u][it[u]]; v = to[e]
                if cap[e] > 0 and lvl[v] == lvl[u]+1:
                    r = dfs(v, min(f, cap[e]))
                    if r: cap[e] -= r; cap[e^1] += r; return r
                it[u] += 1
            return 0
        while dfs(s, 1 << 60): pass
    seen = [False]*n; seen[s] = True; dq = deque([s])
    while dq:
        u = dq.popleft()
        for e in head[u]:
            if cap[e] > 0 and not seen[to[e]]: seen[to[e]] = True; dq.append(to[e])
    A = [u for u in range(a) if seen[1+u]]
    NA = sorted({v for u in A for v in adj[u]})
    lo, hi = (L[k], L[k+1]) if side == "up" else (L[k+1], L[k])
    return [lo[u] for u in A], len(NA), a, b

if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    shape = [int(x) for x in sys.argv[1].split(",")]; k = int(sys.argv[2])
    for side in ("up", "down"):
        A, nA, a, b = witness(shape, k, side)
        print(side, "|A|=", len(A), "|N(A)|=", nA, "levels", a, b, "violates:", nA * a < b * len(A))
        if 0 < len(A) <= 12: print("  A =", A)
