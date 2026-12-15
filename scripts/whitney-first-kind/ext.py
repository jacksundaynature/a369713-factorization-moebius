"""Extended range via the simple-colour law: every shape whose part of multiplicities >= 2
has mass <= 13 (data from fast.py), total mass <= MAXTOT.
Checks Q1 (sign), log-concavity / unimodality of |w|, and prints statistics.
Usage: python3 ext.py MAXTOT data.jsonl ...
"""
import sys, json
from law import load, law_step, P_to_w
from brute import partitions_int

memo = {}


def P(lam):
    lam = tuple(lam)
    if lam in memo:
        return memo[lam]
    assert 1 in lam, lam
    base = list(lam)
    base.remove(1)
    r = law_step(tuple(base), _Proxy())
    memo[lam] = r
    return r


class _Proxy(dict):
    def __getitem__(self, k):
        return P(k)


def checks(w):
    s = [(-1) ** k * x for k, x in enumerate(w)]
    q1 = [k for k, x in enumerate(s) if x < 0]
    a = [abs(x) for x in w]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    lc = [k for k in range(1, len(a) - 1) if a[k] ** 2 < a[k - 1] * a[k + 1]]
    k = 0
    while k + 1 < len(a) and a[k + 1] >= a[k]:
        k += 1
    while k + 1 < len(a) and a[k + 1] <= a[k]:
        k += 1
    uni = k + 1 >= len(a)
    return q1, lc, uni


if __name__ == "__main__":
    D = load(sys.argv[2:])
    MAXTOT = int(sys.argv[1])
    memo.update(D)
    sf = sorted(k for k in D if k and 1 not in k)
    tot = 0
    q1f, lcf, unif = [], [], []
    out = open("ext_%d.jsonl" % MAXTOT, "w")
    for nu in sf + [()]:
        m = sum(nu)
        if m > 13:
            continue
        for k in range(0, MAXTOT - m + 1):
            lam = tuple(nu) + (1,) * k
            if not lam:
                continue
            w = P_to_w(P(lam))
            tot += 1
            q1, lc, uni = checks(w)
            out.write(json.dumps({"shape": lam, "w": w}) + "\n")
            if q1:
                q1f.append((lam, q1))
            if lc:
                lcf.append((lam, lc))
            if not uni:
                unif.append(lam)
    print("shapes checked:", tot)
    print("Q1 failures:", len(q1f))
    for x in q1f:
        print("  ", x)
    print("LC(|w|) failures:", len(lcf))
    for x in lcf:
        print("  ", x)
    print("unimodality failures:", unif)
