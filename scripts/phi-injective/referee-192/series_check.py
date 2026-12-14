"""Integer arithmetic checks of the one-colour generating functions."""
import json
from pathlib import Path


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


def plus(a, b, factor=1):
    c = a[:] + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += factor * x
    while c and c[-1] == 0:
        c.pop()
    return c


def divide(num, den, length):
    assert den[0] == 1
    seq = []
    for i in range(length):
        seq.append((num[i] if i < len(num) else 0) - sum(den[j] * seq[i - j] for j in range(1, min(i + 1, len(den)))))
    return seq


u, v, w, f = [1, -1], [1, 0, 1], [1, 0, 0, 0, -1], [1, 0, -1, 0, -1]
bnum, bden = [1, 0, -1, 1], mul(u, f)
# P = ((1+z^2)+(1-z)^2)/(2(1-z)^2(1+z^2)).
pnum, pden = plus(v, mul(u, u)), [2 * x for x in mul(mul(u, u), v)]
hnum, hden = [0, 0, 0, 0, 0, 1, 1], mul(mul(u, w), f)
assert plus(mul(plus(mul(bnum, pden), mul(pnum, bden), -1), hden), mul(hnum, mul(bden, pden)), -1) == []
b = divide(bnum, bden, 61)
p_twice = divide(pnum, [x // 2 for x in pden], 61)
assert all(x % 2 == 0 for x in p_twice)
p = [x // 2 for x in p_twice]
h = divide(hnum, hden, 61)
assert h == [x - y for x, y in zip(b, p)]
assert p == [(a + 1 + ((-1) ** (a // 2) if a % 2 == 0 else 0)) // 2 for a in range(61)]
# Independently expand z^5(1+z) sum_i z^i sum_j z^(4j)
# times sum_k (z^2+z^4)^k using binomial coefficients.
import math
direct = [0] * 61
for k in range(28):
    for r in range(k + 1):
        e = 5 + 2 * k + 2 * r
        for j in range(15):
            for shift in (0, 1):
                for a in range(e + 4 * j + shift, 61):
                    direct[a] += math.comb(k, r)
assert h == direct
assert h[:5] == [0] * 5 and all(x > 0 for x in h[5:])
rows = [dict(a=a, b=b[a], p=p[a], h=h[a]) for a in range(61)]
Path(__file__).with_name('series_results.json').write_text(json.dumps(rows, indent=2))
print(json.dumps(rows))
