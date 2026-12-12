"""Independent re-implementation (referee, ANS-156) of the homology-level local prover of ANS-154 §4.
Written from the rules as stated in ANS-154 §4.1, NOT from l3tc.py.  Own order relation, own W, own tie-breaking.

Model (ANS-154 §1): elements below z_t are (x, f): x = sorted triple (red counts of the three blue blocks),
f = 1 if a (2,0) block is present.  Valid iff entries >= 0 and at most one entry equal to 1.
Order: (x,f) <= (y,g) iff some permutation s of y has x_i <= y_s(i) for all i and, if f=1, g=0, some y_s(i)-x_i >= 2.

status(t, D) for D a subset of W(t):  None (rules do not apply) or the rank of H~_{a-2}(L(t) minus D).
Rules: (beat) delete w in Q = W - D whose strict up-set in Q is nonempty with a minimum;
       (empty) Q empty -> L - W contractible (flag lemma, needs max(t) >= 2) -> rank 0;
       (cone) c maximal in Q: P' = (t, D+B+{c}), link = (c, (D+B) n L(c));
              rk c = a-1 and both TC -> rank sum;  link rank 0 and P' TC -> rank P'.
Tie-breaking: elements are ordered by their lexicographically smallest deficit vector d (t - d sorted = x),
which depends only on the local type.
"""
import sys
from itertools import permutations, product
sys.setrecursionlimit(1000000)

def valid(x):
    return min(x) >= 0 and sum(1 for v in x if v == 1) <= 1

def leq(x, f, y, g):
    for s in set(permutations(y)):
        if all(x[i] <= s[i] for i in range(3)):
            if f == 1 and g == 0 and not any(s[i] - x[i] >= 2 for i in range(3)):
                continue
            return True
    return False

def less(x, y):  # strict, flagless
    return x != y and leq(x, 0, y, 0)

_W = {}
def Wset(t):
    """W(t) = flagless x in L(t) with h(x) undefined or not in L(t).  Computed by scanning ALL flagless x <= t
    (not only deficit vectors), to test ANS-154's claim that W consists of t - d, d in {0,1}^3."""
    if t in _W: return _W[t]
    a = sum(t); out = {}
    # full scan for a <= 20; beyond, sorted deficits <= 2 suffice (a sorted deficit >= 2 gives an identity gain >= 2,
    # so h(x) <= t and h(x) is defined) -- this is proved by hand in ANS-156, and the full scan tests it for a <= 20
    rng = [range(v + 1) for v in t] if a <= 20 else [range(max(0, v - 2), v + 1) for v in t]
    seen = set()
    for x0 in product(*rng):
        x = tuple(sorted(x0))
        if x in seen: continue
        seen.add(x)
        if x == t or x == (0, 0, 0) or not valid(x): continue
        if not leq(x, 0, t, 0): continue
        hdef = sum(x) + 2 <= a
        if hdef and leq(x, 1, t, 0):  # h(x) in L(t) (h(x) != top since flagged)
            continue
        # smallest deficit representation (for tie-breaking); must exist with d in {0,1}^3
        reps = [d for d in product((0, 1), repeat=3) if tuple(sorted(t[i] - d[i] for i in range(3))) == x]
        if not reps:
            raise RuntimeError(f"W element {x} of {t} is not t-d with d in {{0,1}}^3")
        out[x] = min(reps)
    _W[t] = out
    return out

memo = {}
def status(t, D):
    key = (t, D)
    if key in memo: return memo[key]
    a = sum(t)
    if t == (0, 0, 1):  # L(0,0,1) is empty: H~_{-1} = Z, i.e. TC in degree a-2 = -1 with rank 1
        memo[key] = 1 if not D else None; return memo[key]
    if max(t) < 2:
        memo[key] = None; return None
    Wt = Wset(t)
    Q = set(Wt) - set(D); B = set()
    order = lambda x: Wt[x]
    changed = True
    while changed:
        changed = False
        for w in sorted(Q, key=order):
            up = [y for y in Q if less(w, y)]
            if up and any(all(m == y or less(m, y) for y in up) for m in up):
                Q.remove(w); B.add(w); changed = True
                break
    if not Q:
        memo[key] = 0; return 0
    rem = set(D) | B
    res = None
    for c in sorted(Q, key=order):
        if any(less(c, y) for y in Q): continue
        Pp = status(t, frozenset(rem | {c}))
        if Pp is None: continue
        Dc = frozenset(x for x in rem if less(x, c))
        # sanity: Dc must lie in W(c) (ANS-154 claims W(t) n L(c) is a subset of W(c))
        if not set(Dc) <= set(Wset(c)):
            raise RuntimeError(f"Dc not in W(c): t={t} c={c} Dc={Dc}")
        lk = status(c, Dc)
        if lk is None: continue
        if sum(c) == a - 1:
            res = Pp + lk; break
        if lk == 0:
            res = Pp; break
    memo[key] = res
    return res

def triples(a):
    for p in range(a + 1):
        for q in range(p, a + 1):
            r = a - p - q
            if r >= q and valid((p, q, r)):
                yield (p, q, r)

if __name__ == "__main__":
    N = int(sys.argv[1])
    fails = []; out = []
    for a in range(3, N + 1):
        for t in triples(a):
            v = status(t, frozenset())
            if v is None: fails.append(t)
            out.append((t, v))
    with open(f"myprover_{N}.txt", "w") as f:
        for t, v in out: f.write(f"{t[0]} {t[1]} {t[2]} {v}\n")
    print("N", N, "triples", len(out), "fails", len(fails), fails[:10], "memo", len(memo))
