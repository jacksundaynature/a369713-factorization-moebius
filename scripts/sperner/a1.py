"""REQ-251 (ANS-253): V_(a,1) in the coordinates (mu, j).

An element of V_(a,1) is a pair (mu, j): mu = partition (unmarked p-blocks) with
|mu| = a - j, and the marked block = q plus j copies of p (0 <= j <= a).
rank = a - len(mu).  Upper covers: merge two unmarked parts s,t -> s+t
(mu changes, j fixed), or merge the marked block with a part s (j -> j+s).

Commands:
  python3 a1.py nmp A1 A2          full NMP check for a in [A1, A2], pair by pair
  python3 a1.py stable K           check the stabilisation lemma: the labelled
                                   bipartite graphs between ranks k, k+1 coincide
                                   for a = 2k+2, 2k+3, 2k+4 (k <= K)
  python3 a1.py singleton A        singleton LYM inequalities for a <= A
"""
import sys
import time

from core import dinic_nmp


def parts_exact(total_max, L, maxpart=None):
    """partitions (non-increasing tuples) with exactly L parts and sum <= total_max"""
    if maxpart is None:
        maxpart = total_max
    if L == 0:
        yield ()
        return
    # largest part s, rest L-1 parts each <= s, sum of rest >= L-1
    for s in range(min(maxpart, total_max - (L - 1)), 0, -1):
        for rest in parts_exact(total_max - s, L - 1, s):
            yield (s,) + rest


def level(a, k):
    L = a - k
    return [(mu, a - sum(mu)) for mu in parts_exact(a, L)]


def ups(el):
    mu, j = el
    out = set()
    m = len(mu)
    seen = set()
    for i in range(m):
        for t in range(i + 1, m):
            pr = (mu[i], mu[t])
            if pr in seen:
                continue
            seen.add(pr)
            new = list(mu[:i] + mu[i + 1:t] + mu[t + 1:]) + [mu[i] + mu[t]]
            out.add((tuple(sorted(new, reverse=True)), j))
    for s in set(mu):
        new = list(mu)
        new.remove(s)
        out.add((tuple(new), j + s))
    return out


def downs_count(el):
    mu, j = el
    return j + sum(s // 2 for s in set(mu))


def pair_graph(a, k):
    lo, hi = level(a, k), level(a, k + 1)
    idx = {e: i for i, e in enumerate(hi)}
    adj = [sorted(idx[u] for u in ups(e)) for e in lo]
    return lo, hi, adj


def cmd_nmp(A1, A2):
    for a in range(A1, A2 + 1):
        t0 = time.time()
        W = [len(level(a, k)) for k in range(a + 1)]
        bad = []
        for k in range(a):
            lo, hi, adj = pair_graph(a, k)
            ok, f, tg = dinic_nmp(adj, len(lo), len(hi))
            if not ok:
                bad.append(k)
        print(f"a={a} size={sum(W)} NMP_all={not bad} fail={bad} sec={time.time()-t0:.1f}", flush=True)


def relabel(el, a):
    """a-independent label: (nu, j) with nu = mu - 1 (zeros dropped)"""
    mu, j = el
    return (tuple(x - 1 for x in mu if x > 1), j)


def cmd_stable(K):
    for k in range(K + 1):
        graphs = []
        for a in (2 * k + 2, 2 * k + 3, 2 * k + 4):
            lo, hi, adj = pair_graph(a, k)
            E = frozenset((relabel(lo[i], a), relabel(hi[v], a)) for i in range(len(lo)) for v in adj[i])
            graphs.append((frozenset(relabel(e, a) for e in lo), frozenset(relabel(e, a) for e in hi), E))
        print(f"k={k}: |lo|={len(graphs[0][0])} |hi|={len(graphs[0][1])} |E|={len(graphs[0][2])} "
              f"identical for a=2k+2..2k+4: {graphs[0] == graphs[1] == graphs[2]}", flush=True)


def counts_and_mindown(a):
    """W_k and the minimum down-degree on each rank, by DP over distinct part sizes.
    rank k <-> L = a-k parts; element (mu, j), down = j + sum_{distinct s} floor(s/2)."""
    INF = 10 ** 9
    # N[L][t] = number of partitions with exactly L parts and sum t
    N = [[0] * (a + 1) for _ in range(a + 1)]
    N[0][0] = 1
    for L in range(1, a + 1):
        for t in range(L, a + 1):
            # exactly L parts sum t = partitions of t-L into at most L parts
            # recurrence: p(t,L) = p(t-1,L-1) + p(t-L,L)
            N[L][t] = N[L - 1][t - 1] + N[L][t - L]
    W = [sum(N[a - k]) for k in range(a + 1)]
    # C[L][t] = min over partitions with L parts, sum t, of sum_{distinct s} floor(s/2)
    C = [[INF] * (a + 1) for _ in range(a + 1)]
    C[0][0] = 0
    for s in range(1, a + 1):  # process sizes in increasing order, choose multiplicity
        newC = [row[:] for row in C]
        c = s // 2
        for L in range(a + 1):
            for t in range(a + 1):
                if C[L][t] >= INF:
                    continue
                m = 1
                while L + m <= a and t + m * s <= a:
                    v = C[L][t] + c
                    if v < newC[L + m][t + m * s]:
                        newC[L + m][t + m * s] = v
                    m += 1
        C = newC
    mindown = []
    for k in range(a + 1):
        L = a - k
        best = INF
        for t in range(a + 1):
            if C[L][t] < INF:
                best = min(best, (a - t) + C[L][t])
        mindown.append(best)
    return W, mindown


def cmd_singleton(A):
    worst = None
    for a in range(1, A + 1):
        W, md = counts_and_mindown(a)
        up_ok = all(W[k + 1] <= 2 * W[k] for k in range(a - 1))
        down_ok = all(md[k + 1] * W[k + 1] >= W[k] for k in range(a))
        slack = min((md[k + 1] * W[k + 1] / W[k], k) for k in range(a))
        mode = max(range(a + 1), key=lambda k: W[k])
        print(f"a={a} up_singleton={up_ok} down_singleton={down_ok} "
              f"min ratio md*W_k+1/W_k={slack[0]:.3f} at k={slack[1]} mode={mode}", flush=True)
        if not (up_ok and down_ok):
            worst = a
    print("all ok" if worst is None else f"FAIL at a={worst}")


if __name__ == "__main__":
    c = sys.argv[1]
    if c == "nmp":
        cmd_nmp(int(sys.argv[2]), int(sys.argv[3]))
    elif c == "stable":
        cmd_stable(int(sys.argv[2]))
    elif c == "stablenmp":
        # NMP between ranks k, k+1 at a = 2k+2; by the stabilisation lemma this
        # settles the pair (k, k+1) for every a >= 2k+2
        for k in range(int(sys.argv[2]), int(sys.argv[3]) + 1):
            t0 = time.time()
            lo, hi, adj = pair_graph(2 * k + 2, k)
            ok, f, tg = dinic_nmp(adj, len(lo), len(hi))
            print(f"k={k} a={2*k+2} |lo|={len(lo)} |hi|={len(hi)} NMP={ok} sec={time.time()-t0:.1f}", flush=True)
    elif c == "singleton":
        cmd_singleton(int(sys.argv[2]))
