"""Independent check: enumerate ALL automorphisms explicitly, bottom-up.
Atoms are permuted by backtracking with pairwise pruning (number of common
upper covers); then each higher element x must go to an unused element y of
the same rank with down(y) = phi(down(x)) (branching when several).
No refinement code is shared with vposet.aut_order."""
import sys, json, time
from vposet import build, partitions_of, G_order


def all_autos(up, down, rank, limit=10**6):
    n = len(up)
    byrank = {}
    for v in range(n):
        byrank.setdefault(rank[v], []).append(v)
    R = max(byrank)
    atoms = byrank.get(1, [])
    upset = [set(u) for u in up]
    common = {}
    for a in atoms:
        for b in atoms:
            common[(a, b)] = tuple(sorted(len(down[z]) for z in upset[a] & upset[b]))
    deg = {a: (len(up[a])) for a in atoms}
    order = [v for r in range(2, R + 1) for v in byrank[r]]
    downkey = {}
    for v in order:
        downkey.setdefault((rank[v], frozenset(down[v])), []).append(v)
    res = []

    def extend(phi, k, used):
        if len(res) >= limit:
            return
        if k == len(order):
            res.append(dict(phi))
            return
        x = order[k]
        key = (rank[x], frozenset(phi[z] for z in down[x]))
        for y in downkey.get(key, []):
            if y not in used:
                phi[x] = y
                used.add(y)
                extend(phi, k + 1, used)
                used.discard(y)
                del phi[x]

    def atom_bt(phi, i, used):
        if i == len(atoms):
            extend(phi, 0, set(phi.values()))
            return
        a = atoms[i]
        for b in atoms:
            if b in used or deg[b] != deg[a]:
                continue
            if all(common[(a, c)] == common[(b, phi[c])] for c in atoms[:i]):
                phi[a] = b
                used.add(b)
                atom_bt(phi, i + 1, used)
                used.discard(b)
                del phi[a]
    base = {v: v for v in byrank[0]}
    atom_bt(base, 0, set())
    return res


def main():
    N = int(sys.argv[1])
    maxsize = int(sys.argv[2])
    for n in range(1, N + 1):
        for lam in partitions_of(n):
            if n < int(sys.argv[3]) if len(sys.argv) > 3 else False:
                continue
            el, idx, up, dn, rk = build(lam)
            if len(el) > maxsize or (n >= 7 and set(lam) == {1}):
                print(json.dumps(dict(lam=lam, skipped=len(el))))
                continue
            t = time.time()
            A = all_autos(up, dn, rk)
            print(json.dumps(dict(lam=lam, size=len(el), autB=len(A),
                                  G=G_order(lam), sec=round(time.time() - t, 1))),
                  flush=True)


if __name__ == "__main__":
    import threading
    sys.setrecursionlimit(1000000)
    threading.stack_size(512 * 1024 * 1024)
    t = threading.Thread(target=main)
    t.start()
    t.join()
