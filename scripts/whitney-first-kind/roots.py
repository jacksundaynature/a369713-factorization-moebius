"""Integer roots (searched in |r| <= 60) of chi_lambda beyond the forced ones prod_{i=1}^{s-1}(t-i) (s = #simple colours,
for s>=2; for s<=1 the root 1 from chi(1)=0 is listed as well), and real-rootedness.
Usage: python3 roots.py table.jsonl
"""
import sys, json
from analyze import real_rooted


def ev(c, x):
    v = 0
    for a in c:
        v = v * x + a
    return v


def divide_root(c, r):
    out = []
    acc = 0
    for a in c:
        acc = acc * r + a
        out.append(acc)
    assert out[-1] == 0
    return out[:-1]


def int_roots(c):
    roots = []
    c = list(c)
    while len(c) > 1:
        if c[-1] == 0:
            roots.append(0)
            c = c[:-1]
            continue
        cand = set()
        m = abs(c[-1])
        for d in range(1, min(m, 60) + 1):  # integer roots searched only in |r| <= 60
            if m % d == 0:
                cand |= {d, -d}
        found = False
        for r in sorted(cand, key=abs):
            if ev(c, r) == 0:
                roots.append(r)
                c = divide_root(c, r)
                found = True
                break
        if not found:
            break
    return sorted(roots), c


if __name__ == "__main__":
    for line in open(sys.argv[1]):
        r = json.loads(line)
        lam, w = tuple(r["shape"]), r["w"]
        if len(w) < 2:
            continue
        s = lam.count(1)
        roots, rest = int_roots(w)
        forced = list(range(1, s)) if s >= 2 else [1]
        extra = list(roots)
        for f in forced:
            if f in extra:
                extra.remove(f)
        if extra:
            print(lam, "extra integer roots:", extra, "| residual deg", len(rest) - 1,
                  "| real-rooted" if real_rooted(w) else "")
