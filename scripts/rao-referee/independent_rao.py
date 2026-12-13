"""Independent exact verifier; no imports from the certificate author's code.

Build support partitions from their block inventory, and test refinement by
packing whole source blocks into target blocks. Red singletons fill the
remaining red capacity. All computations use Python integers.
"""
import argparse
import csv
import hashlib
import json
import resource
import time
from functools import lru_cache
from pathlib import Path

BASE = Path(__file__).resolve().parents[2]
CERT = BASE / 'claude' / 'REQ-171'
PUBLIC = BASE / 'public' / 'a369713-factorization-moebius'


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def inventory(a):
    # Enumerate all support partitions, including red singletons.
    blocks = [(1, 0), (2, 0)] + [
        (r, b) for b in range(1, 4) for r in range(a + 1)
        if not (r == 0 and b >= 3)
    ]
    blocks.sort()
    limited = {(2, 0), (1, 1), (0, 2)}
    out = []

    def visit(start, red, blue, chosen):
        if red == blue == 0:
            out.append(tuple(chosen))
            return
        for i in range(start, len(blocks)):
            r, b = blocks[i]
            if r <= red and b <= blue:
                visit(i + (blocks[i] in limited), red-r, blue-b,
                      chosen + [blocks[i]])
    visit(0, a, 3, [])
    return out


def core(partition):
    return tuple(b for b in partition if b != (1, 0))


def packs(source, target):
    """Exact whole-block assignment; only red singleton fillers omitted."""
    if sum(r for r, b in source) > sum(r for r, b in target):
        return False
    source = sorted(source, key=lambda z: (z[1], z[0]), reverse=True)
    bins = list(target)

    def place(i):
        if i == len(source):
            return all(b == 0 for r, b in bins)
        r, b = source[i]
        seen = set()
        for j, cap in enumerate(bins):
            if cap in seen:
                continue
            seen.add(cap)
            if r <= cap[0] and b <= cap[1]:
                bins[j] = (cap[0]-r, cap[1]-b)
                if place(i+1):
                    bins[j] = cap
                    return True
                bins[j] = cap
        return False
    return place(0)


class Poset:
    def __init__(self, a):
        parts = inventory(a)
        parts.sort(key=lambda p: (a+3-len(p), p))
        self.nodes = [core(p) for p in parts]
        self.index = {p: i for i, p in enumerate(self.nodes)}
        assert len(self.index) == len(parts)
        self.rank = [a+3-len(p) for p in parts]
        self.weight = [sum(r for r, b in p) for p in self.nodes]
        n = len(parts)
        self.up = [1 << i for i in range(n)]
        for i, x in enumerate(self.nodes):
            for j in range(i+1, n):
                if self.rank[i] < self.rank[j] and packs(x, self.nodes[j]):
                    self.up[i] |= 1 << j
        self.down = [0]*n
        for i, upper in enumerate(self.up):
            for j in bits(upper):
                self.down[j] |= 1 << i
        self.covers = []
        # Transitive reduction of the complete relation, not an assumption
        # that covers are exactly adjacent nominal ranks.
        for i in range(n):
            remaining = self.up[i] ^ (1 << i)
            cov = 0
            while remaining:
                z = next(bits(remaining))
                cov |= 1 << z
                remaining &= ~self.up[z]
                assert self.rank[z] == self.rank[i] + 1, ('rank gap', i, z)
            generated = 1 << i
            for z in bits(cov):
                generated |= self.up[z]
            assert generated == self.up[i], ('relation not transitive', i)
            self.covers.append(cov)
        assert self.nodes[0] == ((0, 1),)*3 and self.rank[0] == 0
        self.bottom = 0

    def decode(self, encoded):
        blue, flag = encoded
        assert type(flag) is int and flag in (0, 1)
        assert all(len(b) == 2 and type(b[0]) is int and type(b[1]) is int
                   and b[0] >= 0 and b[1] > 0 for b in blue)
        return self.index[tuple(sorted([tuple(b) for b in blue] + [(2, 0)]*flag))]


def published_values():
    vals = {}
    with (PUBLIC / 'data' / 'nu_table.csv').open() as f:
        for row in csv.DictReader(f):
            a, b = int(row['a']), int(row['b'])
            if min(a, b) == 3 and max(a, b) <= 30:
                vals[max(a, b)] = int(row['nu'])
            elif b == 3 and a < 3:
                vals[a] = int(row['nu'])
            elif a == 3 and b < 3 and b > 0:
                vals[b] = int(row['nu'])
    return vals


def verify(p, a, expected):
    start = time.monotonic()
    raw = (CERT / f'rao_cert_{a}.json').read_bytes()
    data = json.loads(raw)
    assert data['a'] == a
    top = p.index[((a, 3),)]
    active = p.down[top]
    assert active == sum(1 << i for i, w in enumerate(p.weight) if w <= a)
    assert p.rank[top] == a+2
    assert p.decode(data['bottom']) == p.bottom and p.decode(data['top']) == top
    cov = [c & active for c in p.covers]
    states = {}
    for entry in data['states']:
        x = p.decode(entry['x'])
        forced = [p.decode(v) for v in entry['F']]
        order = tuple(p.decode(v) for v in entry['order'])
        assert len(forced) == len(set(forced))
        f = sum(1 << v for v in forced)
        assert active >> x & 1
        assert f & ~cov[x] == 0
        assert len(order) == len(set(order))
        assert sum(1 << v for v in order) == cov[x]
        assert set(order[:len(forced)]) == set(forced), ('forced prefix', a, x)
        key = x, f
        assert key not in states, ('duplicate state', a, key)
        states[key] = order

    transitions = {}
    pairs = upper_tests = steps = 0
    # Every supplied state is checked, including any unreachable extras.
    for key, order in states.items():
        x, f = key
        earlier_covers = 0
        children = []
        for j, atom in enumerate(order):
            child_f = cov[atom] & earlier_covers
            child = atom, child_f
            if atom != top:
                assert child in states, ('missing child', a, key, child)
            elif child in states:
                assert states[child] == ()
            children.append(child)
            # union of upper ideals of eligible witnesses z. Test all y,
            # including arbitrarily distant common upper bounds.
            witness_upper = 0
            for z in bits(child_f):
                witness_upper |= p.up[z]
            for earlier in order[:j]:
                common = p.up[earlier] & p.up[atom] & active
                bad = common & ~witness_upper
                assert not bad, ('axiom ii', a, key, earlier, atom, next(bits(bad), None))
                pairs += 1
                upper_tests += bin(common).count('1')
            earlier_covers |= cov[atom]
            steps += 1
        transitions[key] = tuple(children)

    root = p.bottom, 0
    assert root in states
    reached = set()
    def walk(key):
        if key in reached:
            return
        reached.add(key)
        for child in transitions.get(key, ()):
            walk(child)
    walk(root)
    assert {x for x, f in reached} == set(bits(active))

    # For the standard RAO -> CL construction, a turn descends exactly
    # when the next atom belongs to the forced prefix. No restriction is
    # imposed on the first edge. Memoization merges identical rooted states.
    @lru_cache(None)
    def falling(key):
        x, f = key
        if x == top:
            return 1
        return sum(falling(child) for atom, child in
                   zip(states[key], transitions[key]) if f >> atom & 1)
    fall = sum(falling(child) for child in transitions[root])

    # Separate incidence-algebra recurrence; no CL theory used here.
    mu = {}
    for x in bits(active):
        mu[x] = 1 if x == p.bottom else -sum(mu[y] for y in bits(p.down[x] & ~(1 << x)))
    assert fall == (-1)**a * mu[top]
    assert expected is not None, ('missing published comparison', a)
    assert mu[top] == expected, ('published mismatch', a, mu[top], expected)
    return dict(a=a, elements=bin(active).count('1'), states=len(states),
                reachable_states=len(reached), atom_steps=steps,
                atom_pairs=pairs, common_upper_bound_tests=upper_tests,
                falling=fall, mobius=mu[top], published_nu=expected,
                certificate_sha256=hashlib.sha256(raw).hexdigest(),
                seconds=round(time.monotonic()-start, 3), result='PASS')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--max-a', type=int, default=14)
    ap.add_argument('--min-a', type=int, default=1)
    ap.add_argument('--output', default='verification.json')
    args = ap.parse_args()
    start = time.monotonic()
    p = Poset(args.max_a)
    build_seconds = time.monotonic()-start
    print(json.dumps(dict(build_max_a=args.max_a, nodes=len(p.nodes),
                          build_seconds=round(build_seconds, 3))), flush=True)
    expected = published_values()
    results = []
    for a in range(args.min_a, args.max_a+1):
        row = verify(p, a, expected.get(a))
        results.append(row)
        print(json.dumps(row), flush=True)
    result = dict(build_seconds=build_seconds, results=results,
                  elapsed_seconds=time.monotonic()-start,
                  peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                  verifier_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    Path(args.output).write_text(json.dumps(result, indent=2)+'\n')


if __name__ == '__main__':
    main()
