# independent count check for F1 families, t <= 38 (own formulas, cross-checked with direct counts for small t)
from core import hasse
N = 45
p = [0] * (N + 1); p[0] = 1
for k in range(1, N + 1):
    for n in range(k, N + 1): p[n] += p[n - k]
P = lambda n: p[n] if n >= 0 else 0
S = lambda n: sum(P(j) for j in range(n + 1)) if n >= 0 else 0           # |V(a^n v)|
def W(n):                                                                  # |V(a^n v^2)|
    if n < 0: return 0
    tot = sum(P(n - i) for i in range(n + 1))
    for i in range(n + 1):
        for j in range(i, n + 1 - i):
            tot += P(n - i - j)
    return tot
for t in range(0, 6):
    assert S(t) == hasse([(t, 1)])[0].n and W(t) == hasse([(t, 2)])[0].n
eq = {"a^t": [], "a^t v": [], "a^t v^2": []}
for t in range(1, 39):
    # |down{a^2,B}| = 2|V(B)| - |V(B-a^2)|  vs |V(B+a)|
    if t >= 2 and 2 * P(t) - P(t - 2) == P(t + 1): eq["a^t"].append(t)
    if 2 * S(t) - S(t - 2) == S(t + 1): eq["a^t v"].append(t)
for t in range(0, 39):
    if 2 * W(t) - W(t - 2) == W(t + 1): eq["a^t v^2"].append(t)
print(eq)
