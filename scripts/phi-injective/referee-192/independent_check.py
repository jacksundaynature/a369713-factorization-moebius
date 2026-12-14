"""Independent finite checks for REQ-192; no prior task code is imported."""
import argparse
import collections
import hashlib
import itertools
import json
import math
import resource
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def shapes(n, cap=None):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap or n), 1 - 1, -1):
            for tail in shapes(n - a, a):
                yield (a,) + tail


def words(counts):
    if not any(counts):
        yield ()
    else:
        for i, c in enumerate(counts):
            if c:
                nxt = list(counts)
                nxt[i] -= 1
                for tail in words(nxt):
                    yield (i,) + tail


class Poset:
    def __init__(self, units):
        # Insert each labelled occurrence into every existing block or a new
        # block, then forget occurrence labels. This enumerates all partitions.
        states = {()}
        for u in units:
            nxt = set()
            for p in states:
                nxt.add(tuple(sorted(p + (u,))))
                for i in range(len(p)):
                    q = list(p)
                    q[i] += u
                    nxt.add(tuple(sorted(q)))
            states = nxt
        self.parts = sorted(states, key=lambda p: (-len(p), p))
        self.ids = {p: i for i, p in enumerate(self.parts)}
        self.up = []
        for p in self.parts:
            merged = set()
            for i in range(len(p)):
                for j in range(i):
                    q = [p[k] for k in range(len(p)) if k != i and k != j]
                    q.append(p[i] + p[j])
                    merged.add(self.ids[tuple(sorted(q))])
            self.up.append(tuple(sorted(merged)))
        self.bottom = self.ids[tuple(sorted(units))]
        self.top = self.ids[(sum(units),)]

    def chains(self):
        def rec(v, chain):
            for u in self.up[v]:
                if u == self.top:
                    yield chain
                else:
                    yield from rec(u, chain + (u,))
        yield from rec(self.bottom, ())

    def count(self, allowed=None):
        ways = [0] * len(self.parts)
        ways[self.bottom] = 1
        for i in range(len(ways)):
            for j in self.up[i]:
                if allowed is None or allowed[j]:
                    ways[j] += ways[i]
        return ways[self.top]

    def mobius(self, fixed=None):
        # Full transitive order, not just fixed cover relations.
        upper = [0] * len(self.parts)
        for i in reversed(range(len(upper))):
            for j in self.up[i]:
                upper[i] |= (1 << j) | upper[j]
        mu = [0] * len(upper)
        mu[self.bottom] = 1
        for i in range(len(mu)):
            if fixed is not None and not fixed[i]:
                continue
            bits = upper[i]
            while bits:
                b = bits & -bits
                bits -= b
                j = b.bit_length() - 1
                if fixed is None or fixed[j]:
                    mu[j] -= mu[i]
        return mu[self.top]


def add(vec, key, val):
    v = vec.get(key, 0) + val
    if v:
        vec[key] = v
    else:
        vec.pop(key, None)


def boundary(chain):
    return [(chain[:i] + chain[i + 1:], (-1) ** i) for i in range(len(chain))]


def boundary_sum(vec, canon=lambda c: c):
    out = {}
    for c, v in vec.items():
        for face, s in boundary(c):
            add(out, canon(face), v * s)
    return out


def rank_mod(cols, prime):
    basis = {}
    pivcols = []
    for j, col in enumerate(cols):
        v = {i: x % prime for i, x in col.items() if x % prime}
        while v:
            r = min(v)
            a = v[r]
            if r not in basis:
                inv = pow(a, -1, prime)
                basis[r] = {i: x * inv % prime for i, x in v.items()}
                pivcols.append(j)
                break
            for i, x in basis[r].items():
                new = (v.get(i, 0) - a * x) % prime
                if new:
                    v[i] = new
                else:
                    v.pop(i, None)
    return len(basis), sorted(basis), pivcols


def path_data(n):
    # Enumerate every edge permutation of a genuinely labelled path.
    components = []
    for mask in range(1 << (n - 1)):
        blocks = []
        start = 0
        for i in range(n - 1):
            if not mask & (1 << i):
                blocks.append(tuple(range(start, i + 1)))
                start = i + 1
        blocks.append(tuple(range(start, n)))
        components.append(blocks)
    perms = []
    for perm in itertools.permutations(range(n - 1)):
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(n - 1) for j in range(i + 1, n - 1))
        masks = []
        mask = 0
        for e in perm[:-1]:
            mask |= 1 << e
            masks.append(mask)
        comb = all(sum(len(b) > 1 for b in components[s]) == 1 for s in masks)
        perms.append((tuple(masks), sign, comb))
    return components, perms


def check(mu, full_cycles=True, lifts_only=False):
    start = time.monotonic()
    m = sum(mu)
    n = m + 2
    k = len(mu)
    units = [1 << (4 * i) for i in range(k + 2)]
    xu, yu = units[-2:]
    unmarked = [units[i] for i, a in enumerate(mu) for _ in range(a)]
    P = Poset(unmarked + [xu, yu])
    Q = Poset(unmarked + [xu, xu])

    def swapblock(b):
        return b + (((b // xu) % 16) - ((b // yu) % 16)) * (yu - xu)

    tau = [P.ids[tuple(sorted(swapblock(b) for b in p))] for p in P.parts]
    recolor = [Q.ids[tuple(sorted(b + ((b // yu) % 16) * (xu - yu) for b in p))] for p in P.parts]
    fixed = [tau[i] == i for i in range(len(tau))]
    assert all(tau[tau[i]] == i for i in range(len(tau)))
    for i, targets in enumerate(P.up):
        assert {tau[j] for j in targets} == set(P.up[tau[i]])
        assert all(recolor[j] in Q.up[recolor[i]] for j in targets)
    fibres = collections.defaultdict(list)
    for i, j in enumerate(recolor):
        fibres[j].append(i)
    assert all(set(v) == {v[0], tau[v[0]]} for v in fibres.values())

    def tc(c):
        return tuple(tau[v] for v in c)

    def qc(c):
        return tuple(recolor[v] for v in c)

    def orbit(c):
        return min(c, tc(c))

    W = list(words(tuple(mu) + (1,)))
    letterunits = units[:k] + [yu]
    crit = []
    for w in W:
        root = xu
        remaining = list(unmarked + [yu])
        chain = []
        for letter in w[:-1]:
            b = letterunits[letter]
            remaining.remove(b)
            root += b
            chain.append(P.ids[tuple(sorted(remaining + [root]))])
        crit.append(tuple(chain))
    targetcrit = [qc(c) for c in crit]
    assert len(set(crit)) == len(W) == len(set(targetcrit))
    critid = {c: i for i, c in enumerate(crit)}
    qcritid = {c: i for i, c in enumerate(targetcrit)}
    s = [2 if tc(c) == c else 1 for c in crit]
    assert s == [2 if w[0] == k else 1 for w in W]
    for c, q in zip(crit, targetcrit):
        lifts = [()]
        for vertex in q:
            lifts = [a + (v,) for a in lifts for v in fibres[vertex]
                     if not a or v in P.up[a[-1]]]
        assert set(lifts) == {c, tc(c)}

    if lifts_only:
        result = dict(mu=mu, P=len(P.parts), Q=len(Q.parts), critical_chains=len(W),
                      critical_fixed=s.count(2), unique_lift_orbit=True,
                      distinct_target_chains=True,
                      seconds=round(time.monotonic() - start, 3),
                      peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
        tag = '_'.join(map(str, mu))
        (HERE / ('lifts_' + tag + '.json')).write_text(json.dumps(result))
        print(json.dumps(result), flush=True)
        return result

    # Enumerate ALL top simplices and actual chain orbits, independently of
    # the distinguished detecting family. Integer keys reduce memory usage.
    bits = max(1, (len(Q.parts) - 1).bit_length())
    def encode(c):
        out = 0
        for v in c:
            out = (out << bits) | v
        return out
    orbit_fibres = collections.Counter()
    nx = ny = nfixed = 0
    for c in P.chains():
        nx += 1
        t = tc(c)
        if c == t:
            nfixed += 1
        if c <= t:
            ny += 1
            orbit_fibres[encode(qc(c))] += 1
    nz = 0
    for q in Q.chains():
        nz += 1
        assert encode(q) in orbit_fibres
    assert nx == P.count() and nfixed == P.count(fixed)
    assert ny == (nx + nfixed) // 2 and nz == Q.count() == len(orbit_fibres)
    assert all(orbit_fibres[encode(q)] == 1 for q in targetcrit)
    max_orbits = max(orbit_fibres.values())
    del orbit_fibres

    # Exhaustive augmented cellular identities in every dimension, m <= 4.
    allcells_checked = 0
    if m <= 4:
        cells = {()}
        for c in P.chains():
            for mask in range(1 << m):
                cells.add(tuple(c[j] for j in range(m) if mask & (1 << j)))
        for c in cells:
            assert not boundary_sum(dict(boundary(c)))
            oc = orbit(c)
            norm = {c: 1}
            add(norm, tc(c), 1)
            left = boundary_sum(norm)
            right = {}
            for f, v in boundary_sum({oc: 1}, orbit).items():
                add(right, f, v)
                add(right, tc(f), v)
            assert left == right
            image = {}
            for f, v in norm.items():
                add(image, orbit(f), v)
            assert image == {oc: 2}
            assert boundary_sum({qc(c): 1}) == {qc(f): v for f, v in boundary(c)}
            allcells_checked += 1

    components, permutations = path_data(n)
    chosen = permutations if full_cycles else [p for p in permutations if p[2]]
    M, A = [], []
    cycle_count = 0
    for col, w in enumerate(W):
        labels = [xu] + [letterunits[i] for i in w]
        lookup = [P.ids[tuple(sorted(sum(labels[i] for i in b) for b in comp))]
                  for comp in components]
        mc, ac, cc = {}, {}, {}
        yc, zc = {}, {}
        for masks, sign, iscomb in chosen:
            c = tuple(lookup[mask] for mask in masks)
            t = tc(c)
            q = qc(c)
            if c in critid:
                add(cc, critid[c], sign)
            if t in critid:
                add(ac, critid[t], sign)
            if q in qcritid:
                add(mc, qcritid[q], sign)
            if full_cycles:
                add(yc, min(c, t), sign)
                add(zc, q, sign)
        assert cc == {col: 1}
        if full_cycles:
            assert not boundary_sum(yc, orbit)
            assert not boundary_sum(zc)
            cycle_count += 1
        for row in set(ac) | set(mc) | {col}:
            assert s[row] * mc.get(row, 0) == ac.get(row, 0) + (row == col)
        M.append(mc)
        A.append(ac)
    for j, col in enumerate(A):
        square = {}
        for i, v in col.items():
            for r, u in A[i].items():
                add(square, r, v * u)
        assert square == {j: 1}
    N = math.factorial(m + 1) // math.prod(math.factorial(a) for a in mu)
    t = 0 if any(a % 2 for a in mu) else (-1) ** (m // 2) * math.factorial(m // 2) // math.prod(math.factorial(a // 2) for a in mu)
    trace = sum(A[j].get(j, 0) for j in range(N))
    source_euler = P.mobius()
    fixed_euler = P.mobius(fixed)
    assert N == len(W) and trace == t
    assert source_euler == (-1) ** (m - 1) * N
    assert fixed_euler == (-1) ** (m - 1) * t
    nplus = (N + t) // 2
    certificates = []
    for prime in (1000003, 1000033):
        rank, rows, cols = rank_mod(M, prime)
        assert rank == nplus
        certificates.append(dict(prime=prime, rank=rank, rows=rows, cols=cols))
    result = dict(mu=mu, m=m, P=len(P.parts), Q=len(Q.parts), X_top=nx,
                  Y_top=ny, Z_top=nz, fixed_top=nfixed, max_lift_orbits=max_orbits,
                  N=N, t=t, rank=nplus, critical_fixed=s.count(2),
                  all_augmented_cells_checked=allcells_checked,
                  full_path_cycles_checked=cycle_count,
                  path_permutations_enumerated=len(permutations),
                  path_permutations_evaluated=len(chosen) * N,
                  source_mobius=source_euler, fixed_mobius=fixed_euler,
                  target_mobius=Q.mobius(),
                  seconds=round(time.monotonic() - start, 3),
                  peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    tag = '_'.join(map(str, mu))
    artifact = dict(result=result, words=W, stabilizers=s, matrix=M,
                    action=A, certificates=certificates)
    (HERE / ('certificate_' + tag + '.json')).write_text(json.dumps(artifact, separators=(',', ':')))
    print(json.dumps(result), flush=True)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('shape', nargs='*')
    parser.add_argument('--mass', type=int)
    parser.add_argument('--lifts-only', action='store_true')
    args = parser.parse_args()
    cases = list(shapes(args.mass)) if args.mass else [tuple(map(int, s.split(','))) for s in args.shape]
    for mu in cases:
        check(mu, sum(mu) <= 5, args.lifts_only)
