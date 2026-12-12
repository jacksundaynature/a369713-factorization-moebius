#!/usr/bin/env python3
"""Check the exceptional sets W, relations (8),(17), the beat-point deletions and
the links of ANS-158 sections 3-4, inside the support poset S."""
import sys
sys.setrecursionlimit(10000)
from check158 import *

PR = (2, 3, 10007)
def H(P, I):
    h, n = homology(P, I, PR, True)
    vals = list(h.values())
    return vals[0] if all(v == vals[0] for v in vals) else fmt(h)

def flagless(x): return (2, 0) not in x
def add_flag(x):
    if x.count((1, 0)) < 2: return None
    l = list(x); l.remove((1, 0)); l.remove((1, 0)); l.append((2, 0)); return norm(l)

def W_of(I, P):
    Ps = set(P); W = []
    for x in P:
        if flagless(x):
            f = add_flag(x)
            if f is None or f not in Ps:
                W.append(x)
    return W

def name(x, tot, names):
    return names.get(x, str([b for b in x if b != (1, 0)]))

def upper_set(I, Pset, x):
    return {y for y in Pset if y != x and I.le(x, y)}

def is_upper_beat(I, Pset, x, m):
    U = upper_set(I, Pset, x)
    return m in U and all(I.le(m, y) for y in U)

ok = True
def check(cond, msg):
    global ok
    print(("OK   " if cond else "FAIL ") + msg)
    if not cond: ok = False

for (k, l) in [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6)]:
    a = k + l
    I = Interval(J(k, l, a)); P = I.open_below(I.t, S=True); Pset = set(P)
    c, d, e = J(k, l - 1, a), J(k - 1, l, a), J(k - 1, l - 1, a)
    z, u, v, w = D(0, k, l, a), D(0, k - 1, l, a), D(0, k, l - 1, a), D(0, k - 1, l - 1, a)
    names = {c: 'c', d: 'd', e: 'e', z: 'z', v: 'v', w: 'w', u: 'u'}
    W = W_of(I, P)
    Wn = sorted(name(x, a, names) for x in W)
    print(f"-- Q_{{{k},{l}}}: |P|={len(P)} W={Wn}")
    B = [x for x in P if x not in set(W)]
    check(H(B, I) == {}, f"B acyclic for ({k},{l})")
    # W upper set
    check(all(y in set(W) for x in W for y in upper_set(I, Pset, x)), "W is an upper set")
    # covers inside W
    Wset = set(W)
    covers = []
    for x in W:
        for y in W:
            if x != y and I.le(x, y) and not any(I.le(x, m) and I.le(m, y) and m not in (x, y) for m in Pset):
                covers.append(f"{name(x,a,names)}<{name(y,a,names)}")
    print("     covers in W:", sorted(covers))
    # deletions: c, e under d, v under z, w under u
    cur = set(Pset); cur.discard(c)
    for (x, m) in [(e, d), (v, z), (w, u)]:
        if x in cur and x in Wset and x != u:
            check(is_upper_beat(I, cur, x, m), f"{names[x]} is upper beat point under {names[m]}")
            cur.discard(x)
    R = cur
    check(R == set(B) | {u, d, z}, "R = B u {u,d,z}")
    Rd = R - {d}
    check(is_upper_beat(I, Rd, u, z), "u upper beat under z in R\\{d}")
    linkz = [x for x in B if I.le(x, z) and x != z]
    check(H(linkz, I) == {}, "link of z in B acyclic")
    linkd = [x for x in R if I.le(x, d) and x != d]
    hd = H(linkd, I)
    check(hd == {}, f"link of d in R acyclic (size {len(linkd)})")
    if (k, l) == (1, 2):
        Lde = [x for x in I.open_below(d, S=True) if x != e]
        check(sorted(Lde) == sorted(linkd), "link of d = L(d)\\{e}")
        up = rel(I, Lde)
        edges = sum(len(up[x]) for x in Lde)
        print("     L(d)\\{e}:", [[b for b in x if b != (1, 0)] for x in Lde], "edges", edges)
    if l >= 4 and k == 2:
        # beat point claim in Q_{1,l}\{J(1,l-1)} for D(0,1,l-1)
        I1 = Interval(J(1, l, 1 + l)); P1 = set(I1.open_below(I1.t, S=True)) - {J(1, l - 1, 1 + l)}
        check(is_upper_beat(I1, P1, D(0, 1, l - 1, 1 + l), D(0, 1, l, 1 + l)), "D(0,1,l-1) upper beat under D(0,1,l) in punctured Q_{1,l}")
    Pc = [x for x in P if x != c]
    check(H(Pc, I) == {}, "P\\{c} acyclic")

print("-- Q_{3,2}")
k, l, a = 3, 2, 5
I = Interval(J(3, 2, 5)); P = I.open_below(I.t, S=True); Pset = set(P)
c, d, e = J(3, 1, a), J(2, 2, a), J(2, 1, a)
z1, z2, u, v = D(0, 2, 3, a), D(1, 2, 2, a), D(0, 2, 2, a), D(0, 1, 3, a)
names = {c: 'c', d: 'd', e: 'e', z1: 'z1', z2: 'z2', u: 'u', v: 'v'}
W = W_of(I, P); Wset = set(W)
print("W =", sorted(name(x, a, names) for x in W))
covers = []
for x in W:
    for y in W:
        if x != y and I.le(x, y) and not any(I.le(x, m) and I.le(m, y) and m not in (x, y) for m in Pset):
            covers.append(f"{name(x,a,names)}<{name(y,a,names)}")
print("covers in W:", sorted(covers))
B = [x for x in P if x not in Wset]
check(H(B, I) == {}, "B acyclic")
cur = set(Pset) - {c}
check(is_upper_beat(I, cur, e, d), "e beat under d"); cur.discard(e)
check(is_upper_beat(I, cur, v, z1), "v beat under z1"); cur.discard(v)
check(cur == set(B) | {u, d, z1, z2}, "R = B u {u,d,z1,z2}")
T = set(B) | {u, z2}
check(is_upper_beat(I, T, u, z2), "u beat under z2 in B u {u,z2}")
check(H(list(T), I) == {}, "B u {u,z2} acyclic")
lz1 = [x for x in T if I.le(x, z1)]
lz1b = [x for x in I.open_below(z1, S=True) if x != v]
check(sorted(lz1) == sorted(lz1b), "link of z1 = L(z1)\\{v}")
print("H(L(z1)\\{v}) =", H(lz1, I))
print("H(R\\{d}) =", H(list(cur - {d}), I))
ld = [x for x in cur if I.le(x, d) and x != d]
check(H(ld, I) == {}, "link of d in R acyclic")
print("H(P\\{c}) =", H([x for x in P if x != c], I), " H(L(c)) =", H(I.open_below(c, S=True), I))
print("ALL OK" if ok else "SOME FAILURES")
