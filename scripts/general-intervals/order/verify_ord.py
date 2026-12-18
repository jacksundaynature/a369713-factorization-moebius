"""Independent check (no import of ordcore.py or DIA/core.py) of an example where steps 1-3 of Conjecture 7.1
(paper 6) give results without a local gluing between them.
Checks, from the definitions:
 1. (W,y) sum-free, reduced; G1, G2 separated (Definition 5.1, (C1)(C2)(C3)).
 2. F1 = replacement at G1, F2 = replacement at G2: sum-free, reduced; the candidate groups u^k v^eps
    (k = 3, 4) and their (C1)(C2)(C3); F1, F2 have more than one realization (so not value-injective).
 3. F1, F2 (and (W,y)) do not split by Proposition 2.6: every split satisfying (P1) has a group lying in M of
    both parts, and then (P2) fails (merging that group in either part gives the same element).
 4. No local gluing F1 -> F2: colour refinement of (M, inclusion, realizations), which every bijection
    satisfying (a) with r = 1 and (b) of Definition 1.2 preserves, gives different colour counts.
Values: positive integers (or vectors). Usage: python3 verify_ord.py example.json [index]"""
import sys, json
from collections import Counter
from itertools import combinations


def vadd(a, b): return tuple(x + y for x, y in zip(a, b))
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def vsum(g):
    s = tuple(0 for _ in g[0])
    for x in g:
        s = vadd(s, x)
    return s


def realizations(W, y):
    """partitions of W into classes with sums y: classes are built one at a time, each containing the
    largest remaining element, from elements in decreasing order"""
    W = sorted(W, reverse=True)
    out = set()

    def rec(rest, targets, acc):
        if not rest:
            if not targets:
                out.add(tuple(sorted(acc)))
            return
        first = rest[0]; others = rest[1:]
        for t in set(targets):
            need = vsub(t, first)
            if min(need) < 0:
                continue
            # choose a submultiset of others with sum need (by index, skipping equal duplicates)
            def pick(i, need, chosen):
                if not any(need):
                    cls = tuple(sorted([first] + [others[j] for j in chosen]))
                    rem = [others[j] for j in range(len(others)) if j not in set(chosen)]
                    tg = list(targets); tg.remove(t)
                    rec(rem, tg, acc + [cls])
                    return
                prev = None
                for j in range(i, len(others)):
                    if others[j] == prev:
                        continue
                    n2 = vsub(need, others[j])
                    if min(n2) < 0:
                        continue
                    prev = others[j]
                    pick(j + 1, n2, chosen + [j])
            pick(0, need, [])
    rec(W, sorted(y), [])
    return sorted(out)


def subgroups(c):
    return {s for r in range(2, len(c) + 1) for s in combinations(c, r)}


def Mset(R):
    M = set()
    for r in R:
        for c in r:
            if len(c) >= 2:
                M |= subgroups(c)
    return M


def sum_free(W, M):
    return not ({vsum(g) for g in M} & set(W))


def reduced(R, y):
    return all(any(len(c) >= 2 and vsum(c) == t for r in R for c in r) for t in set(y))


def replace(W, y, u, k, v):
    G = tuple(sorted([u] * k + ([v] if v else [])))
    b = vsum(G)
    yy = list(y); yy.remove(b)
    return sorted(list(W) + [u]), sorted(yy + [vadd(u, u), vsub(b, u)])


def separated(W, y, u, k, v):
    G = tuple(sorted([u] * k + ([v] if v else [])))
    b = vsum(G)
    if b not in y:
        return (False, None, None)
    R = realizations(W, y); M = Mset(R)
    uv = tuple(sorted((u, v))) if v else None
    TG = {g for g in subgroups(G) if g != uv}
    c1 = bool(R) and all(G in r and all(c.count(u) <= 1 for c in (lambda L: (L.remove(G), L)[1])(list(r))) for r in R)
    c2 = not ({vsum(g) for g in TG} & {vsum(h) for h in M if h not in TG})
    if not c1:
        return (c1, c2, None)
    W2, y2 = replace(W, y, u, k, v)
    R2 = realizations(W2, y2); M2 = Mset(R2)
    A = (u, u); B = tuple(sorted([u] * (k - 1) + ([v] if v else [])))
    ok = True
    for r in R2:
        L = list(r)
        if A not in L:
            ok = False; break
        L.remove(A)
        if B not in L:
            ok = False; break
        L.remove(B)
        if any(c.count(u) > 1 for c in L):
            ok = False; break
    c3 = ok and not ({vsum(g) for g in TG if g in M2} & {vsum(h) for h in M2 if h not in TG})
    return (c1, c2, c3)


def candidates(W, y):
    cW = Counter(W)
    for u in sorted(cW):
        for k in (3, 4):
            if cW[u] >= k:
                for v in [None] + sorted(x for x in cW if x != u):
                    G = [u] * k + ([v] if v else [])
                    if vsum(G) in y:
                        yield (u, k, v)


def no_split_certificate(W, y, R):
    r0 = R[0]
    n = 0
    for size in range(1, len(r0)):
        for S in combinations(range(len(r0)), size):
            W1 = sorted(x for i in S for x in r0[i]); y1 = sorted(vsum(r0[i]) for i in S)
            # (P1): every realization has classes with sums y1 and content W1
            good = True
            for r in R:
                if not any(sorted(vsum(r[i]) for i in T) == y1 and sorted(x for i in T for x in r[i]) == W1
                           for T in combinations(range(len(r)), size)):
                    good = False; break
            if not good:
                continue
            n += 1
            W2 = sorted((Counter(W) - Counter(W1)).elements()); y2 = sorted((Counter(y) - Counter(y1)).elements())
            if not (Mset(realizations(W1, y1)) & Mset(realizations(W2, y2))):
                return n, False
    return n, True


def refinement(sides):
    D = []
    for M, R in sides:
        L = sorted(M); ix = {g: i for i, g in enumerate(L)}
        up = [[] for _ in L]; dn = [[] for _ in L]
        for g in L:
            for h in subgroups(g):
                if h != g:
                    dn[ix[g]].append(ix[h]); up[ix[h]].append(ix[g])
        RL = [[ix[c] for c in r if len(c) >= 2] for r in R]
        mem = [[j for j, r in enumerate(RL) for c in r if c == i] for i in range(len(L))]
        col = [(len(L[i]), len(mem[i])) for i in range(len(L))]
        D.append((L, up, dn, RL, mem, col))
    cols = [d[5] for d in D]
    for rnd in range(40):
        if Counter(cols[0]) != Counter(cols[1]):
            return rnd, False
        sigs = []
        for (L, up, dn, RL, mem, _), col in zip(D, cols):
            sigs.append([(col[i], tuple(sorted(col[j] for j in up[i])), tuple(sorted(col[j] for j in dn[i])),
                          tuple(sorted(tuple(sorted(col[c] for c in RL[j])) for j in mem[i]))) for i in range(len(L))])
        code = {s: n for n, s in enumerate(sorted(set(sigs[0]) | set(sigs[1])))}
        new = [[code[s] for s in sg] for sg in sigs]
        if len(set(new[0]) | set(new[1])) == len(set(cols[0]) | set(cols[1])) and rnd > 0:
            return rnd, Counter(new[0]) == Counter(new[1])
        cols = new
    return 40, Counter(cols[0]) == Counter(cols[1])


def main():
    ex = json.load(open(sys.argv[1]))[int(sys.argv[2]) if len(sys.argv) > 2 else 0]
    W = sorted(tuple(w) for w in ex['W']); y = sorted(tuple(t) for t in ex['y'])
    u1, k1, e1, v1 = tuple(ex['g1'][0]), ex['g1'][1], ex['g1'][2], ex['g1'][3]
    u2, k2, e2, v2 = tuple(ex['g2'][0]), ex['g2'][1], ex['g2'][2], ex['g2'][3]
    v1 = tuple(v1) if e1 else None; v2 = tuple(v2) if e2 else None
    sides = {}
    for name, (Wa, ya) in (('(W,y)', (W, y)), ('F1', replace(W, y, u1, k1, v1)), ('F2', replace(W, y, u2, k2, v2))):
        R = realizations(Wa, ya); M = Mset(R)
        print(name, '|W|', len(Wa), 'y', [t[0] if len(t) == 1 else t for t in ya])
        print('   realizations', len(R), '|M|', len(M), 'sum-free', sum_free(Wa, M), 'reduced', reduced(R, ya))
        for (u, k, v) in candidates(Wa, ya):
            print('   candidate', (u[0] if len(u) == 1 else u), k, (v[0] if v and len(v) == 1 else v), '(C1,C2,C3) =', separated(Wa, ya, u, k, v))
        n, cert = no_split_certificate(Wa, ya, R)
        print('   splits with (P1):', n, '; each has a group common to both M (so no splitting):', cert)
        sides[name] = (M, R)
    rd, same = refinement([sides['F1'], sides['F2']])
    print('colour refinement F1 vs F2: stopped at round', rd, '; colour counts equal:', same)
    print('=> local gluing F1 -> F2 impossible' if not same else '=> refinement does not exclude a local gluing')


if __name__ == '__main__':
    main()
