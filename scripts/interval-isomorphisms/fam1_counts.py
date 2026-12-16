# family 1 counts: |V(B+a)| vs |[0,{a^2,B}]| = 2|V(B)| - |V(B-a^2)|, for B = a^t, a^t v, a^t v^2
import sys
sys.path.insert(0, '../REQ-257')
from vposet import build_up, bottom_of
from lib import lower_pos
N = 40
p = [1] + [0] * N
for k in range(1, N + 1):
    for n in range(k, N + 1): p[n] += p[n - k]
def V0(n): return p[n] if n >= 0 else 0
def V1(n): return sum(p[j] for j in range(n + 1)) if n >= 0 else 0
def V2(n):
    if n < 0: return 0
    return V1(n) + sum((s // 2 + 1) * p[n - s] for s in range(n + 1))
# sanity against direct enumeration
for n in range(0, 6):
    assert V2(n) == len(build_up(bottom_of(tuple(x for x in (n, 2) if x)))) if n else True
    assert V1(n) == len(build_up(bottom_of(tuple(x for x in (n, 1) if x)))) if n else True
for name, V, tmin in [('a^t', V0, 2), ('a^t v', V1, 1), ('a^t v^2', V2, 0)]:
    eq = [t for t in range(tmin, N - 1) if V(t + 1) == 2 * V(t) - V(t - 2)]
    sign = set((V(t + 1) > 2 * V(t) - V(t - 2)) - (V(t + 1) < 2 * V(t) - V(t - 2)) for t in range(10, N - 1))
    print(name, 'equal counts for t in', eq, '; sign of |V(B+a)|-|[0,{a2,B}]| for 10<=t<=%d:' % (N - 2), sign)
    print('   t:', [(t, V(t + 1), 2 * V(t) - V(t - 2)) for t in range(tmin, 9)])
