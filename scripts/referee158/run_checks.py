#!/usr/bin/env python3
import sys
sys.setrecursionlimit(10000)
from check158 import *

PR = (2, 3, 10007)

def H(P, I, reduce=True):
    h, n = homology(P, I, PR, reduce)
    vals = list(h.values())
    same = all(v == vals[0] for v in vals)
    return (vals[0] if same else fmt(h)), n

print("== 1. Q_{k,l} = L(J(k,l)) in V and in S (reduced Betti, GF(2),GF(3),GF(10007) agree unless shown)")
for a in range(1, 8):
    for l in range(0, a + 1):
        k = a - l
        I = Interval(J(k, l, a))
        PV = I.open_below(I.t)
        PS = I.open_below(I.t, S=True)
        hv, nv = H(PV, I)
        hs, ns = H(PS, I)
        print(f"Q_{{{k},{l}}} a={a}: |V|={len(PV)} |S|={len(PS)} H_V={hv} H_S={hs}")
sys.stdout.flush()

print("== 2. punctured Q_{k,l} \\ {J(k,l-1)} (in S and V)")
for k in (1, 2, 3):
    for l in range(1, 8 - k):
        a = k + l
        I = Interval(J(k, l, a))
        c = J(k, l - 1, a)
        PS = [x for x in I.open_below(I.t, S=True) if x != c]
        PV = [x for x in I.open_below(I.t) if x != c]
        print(f"Q_{{{k},{l}}}\\c: H_S={H(PS, I)[0]} H_V={H(PV, I)[0]}")
sys.stdout.flush()

print("== 3. triples L(1,p,q) vs L(p,q), and repeated-1 triples (in V)")
def pairtop(p, q, tot):
    return norm(((p, 1), (q, 1)) + ((1, 0),) * (tot - p - q))
for (p, q) in [(0, 2), (0, 3), (2, 2), (2, 3), (0, 4), (2, 4), (3, 3), (0, 5), (2, 5), (3, 4)]:
    a = 1 + p + q
    I = Interval(D(1, p, q, a)); h1 = H(I.open_below(I.t), I)[0]
    I2 = Interval(pairtop(p, q, p + q)); h2 = H(I2.open_below(I2.t), I2)[0]
    print(f"L(1,{p},{q})={h1}   L({p},{q})={h2}")
for r in range(0, 5):
    I = Interval(D(1, 1, r, 2 + r)); print(f"L(1,1,{r}) in V: {H(I.open_below(I.t), I)[0]}")
sys.stdout.flush()

print("== 4. V-bar_{k,2} (for nu(k,2)) and V-bar_{a,3}")
for k in range(1, 7):
    I = Interval(((k, 2),)); print(f"Vbar_{{{k},2}}: {H(I.open_below(I.t), I)[0]}")
for a in range(1, 6):
    I = Interval(((a, 3),))
    P = I.open_below(I.t, S=True)
    print(f"Vbar_{{{a},3}} (via S): {H(P, I)[0]}   |S|={len(P)}")
    if a <= 4:
        print(f"Vbar_{{{a},3}} (in V): {H(I.open_below(I.t), I)[0]}")
    sys.stdout.flush()
