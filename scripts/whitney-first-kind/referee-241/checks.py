import json, sys, itertools, time
from math import factorial, comb
from whit import whitney, mu, elements, refinements

auth = {tuple(json.loads(l)["shape"]): json.loads(l)["w"] for l in open("../REQ-239/table_all_13.jsonl")}
mine = {tuple(json.loads(l)["shape"]): json.loads(l)["w"] for l in open("mine11.jsonl")}
print("compared", len(mine), "mismatch", [s for s in mine if auth.get(s) != mine[s]])
print("sum zero", all(sum(w) == 0 for s, w in mine.items() if sum(s) >= 2))

W = {}
def wv(lam):
    key = tuple(sorted((c for c in lam if c > 0), reverse=True))
    if key not in W:
        W[key] = mine[key] if key in mine else whitney(key)
    return W[key]

def P(lam):  # P(t) as dict exponent->coef ; P = sum_k w_k t^{n-k}
    key = tuple(c for c in lam if c > 0)
    if not key: return {0: 1}
    n = sum(key); w = wv(key)
    return {n - k: c for k, c in enumerate(w)}

def add(a, b, c=1, shift=0):
    for e, v in b.items():
        a[e + shift] = a.get(e + shift, 0) + c * v

def thmA(lam):
    rhs = {}
    for b in itertools.product(*[range(c + 1) for c in lam]):
        t = sum(b); m = factorial(t)
        for x in b: m //= factorial(x)
        add(rhs, P([c - x for c, x in zip(lam, b)]), (-1) ** t * m, 1)
    lhs = P(list(lam) + [1])
    return {e: v for e, v in rhs.items() if v} == {e: v for e, v in lhs.items() if v}

for lam in [(2,), (3,), (2, 2), (3, 2), (4, 1), (2, 1, 1), (3, 3), (4, 2), (2, 2, 2), (5, 2), (3, 2, 1), (4, 3), (6, 2)]:
    print("thmA", lam, thmA(lam))

def falling(k):  # (t)_k as dict
    p = {0: 1}
    for i in range(k):
        q = {}
        add(q, p, 1, 1); add(q, p, -i, 0)
        p = q
    return p

def mul(a, b):
    r = {}
    for e, v in b.items(): add(r, a, v, e)
    return r

def thmB(lam, k):
    R = {}
    for b in itertools.product(*[range(c + 1) for c in lam]):
        t = sum(b); m = factorial(t)
        for x in b: m //= factorial(x)
        add(R, P([c - x for c, x in zip(lam, b)]), (-1) ** t * comb(t + k - 1, k - 1) * m)
    rhs = mul(falling(k), R)   # = P_{(lam,1^k)}
    lhs = P(list(lam) + [1] * k)
    return {e: v for e, v in rhs.items() if v} == {e: v for e, v in lhs.items() if v}

for lam, k in [((2,), 2), ((2,), 3), ((3,), 2), ((2, 2), 2), ((3, 2), 2), ((2, 2), 3), ((4, 2), 2), ((3, 3), 2), ((2, 1), 3), ((), 4), ((5,), 4)]:
    print("thmB", lam, k, thmB(lam, k))

# Corollary C sign identity: Q_{(lam,1)} = t sum m_b Q_{lam-b}, check positivity numerically on (7,6,1) via author data
# L2 stability: w_k(lam) = w_k(min(lam_i,2k))
cnt = bad = 0
for s, w in mine.items():
    for k in range(len(w)):
        t = tuple(sorted((min(c, 2 * k) for c in s), reverse=True))
        t = tuple(c for c in t if c > 0)
        if t in mine and k < len(mine[t]):
            cnt += 1
            if mine[t][k] != w[k]: bad += 1; print("L2 bad", s, k)
print("L2 comparisons", cnt, "bad", bad)

def lc(w):
    a = [abs(x) for x in w]
    return [k for k in range(1, len(a) - 1) if a[k] ** 2 < a[k - 1] * a[k + 1]]
for s in [(2, 2), (3, 2), (4, 2), (3, 3), (5, 1), (4, 3), (5, 2), (6, 2), (7, 2), (8, 2), (4, 4), (5, 3), (6, 3), (5, 4), (6, 4), (5, 5), (6, 5), (6, 6)]:
    w = wv(s); print("D", s, w[:6], "LCfail at", lc(w))

# (5,5): individual mu sign violations but alternating sum
neg = [(x, mu(x)) for x in elements((5, 5)) if (-1) ** (10 - len(x)) * mu(x) < 0]
print("(5,5) sign-violating mu:", neg[:5], "count", len(neg))
print("(5,5) w", wv((5, 5)))
t0 = time.time()
w76 = whitney((7, 6)); print("(7,6) w", w76, "time", round(time.time() - t0), "s")
