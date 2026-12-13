"""Additional independent small-instance checks of the referee verifier."""
import json
from collections import Counter
from functools import lru_cache
from independent_rao import CERT, Poset, bits, core, inventory, published_values


def merge_graph(a):
    bottom = tuple(sorted([(1, 0)]*a + [(0, 1)]*3))
    edges = {}
    pending = [bottom]
    while pending:
        x = pending.pop()
        if x in edges:
            continue
        children = set()
        for i in range(len(x)):
            for j in range(i+1, len(x)):
                z = [b for k, b in enumerate(x) if k not in (i, j)]
                z.append((x[i][0]+x[j][0], x[i][1]+x[j][1]))
                children.add(tuple(sorted(z)))
        edges[x] = children
        pending.extend(children - edges.keys())
    @lru_cache(None)
    def upper(x):
        return frozenset({x}.union(*(upper(y) for y in edges[x])))
    return edges, upper


def allowed(p):
    counts = Counter(p)
    return (all(not ((r == 0 or b == 0) and r+b >= 3) for r, b in p)
            and all(counts[v] <= 1 for v in [(2, 0), (1, 1), (0, 2)]))


def check(a):
    p = Poset(a)
    graph, upper = merge_graph(a)
    support = {x for x in graph if allowed(x)}
    assert support == set(inventory(a))
    comparisons = 0
    for x in support:
        for y in support:
            i, j = p.index[core(x)], p.index[core(y)]
            assert (y in upper(x)) == bool(p.up[i] >> j & 1)
            comparisons += 1
    data = json.loads((CERT / f'rao_cert_{a}.json').read_text())
    orders = {(p.decode(s['x']), frozenset(p.decode(t) for t in s['F'])):
              tuple(p.decode(t) for t in s['order']) for s in data['states']}
    top = p.decode(data['top'])
    checked = paths = 0
    root_falling = None
    # Doubled labels are integers. At a noninitial edge, label =
    # incoming_label + 2*j - 2*|F| - 1 (j starts at 1).
    # For each rooted state enumerate ALL chains and ALL target endpoints.
    for key in orders:
        x, forced = key
        if x == top:
            continue
        sequences = {}
        def extend(state, labels):
            nonlocal paths
            u, f = state
            if labels:
                sequences.setdefault(u, []).append(labels)
                paths += 1
            earlier = 0
            for j, v in enumerate(orders[state], 1):
                next_f = frozenset(bits(p.covers[v] & earlier))
                label = 2*j if not labels else labels[-1] + 2*j - 2*len(f) - 1
                extend((v, next_f), labels + (label,))
                earlier |= p.covers[v]
        extend(key, ())
        for target, seqs in sequences.items():
            rising = [s for s in seqs if all(u < v for u, v in zip(s, s[1:]))]
            assert len(rising) == 1 and rising[0] == min(seqs), (a, key, target)
            checked += 1
        if x == p.bottom and not forced:
            root_falling = sum(all(u > v for u, v in zip(s, s[1:]))
                               for s in sequences[top])
            assert root_falling == abs(published_values()[a])
    return dict(a=a, full_V_elements=len(graph), support_elements=len(support),
                ordered_pair_comparisons=comparisons,
                rooted_state_target_intervals=checked,
                enumerated_chain_segments=paths, explicit_label_falling=root_falling,
                result='PASS')


def endpoint_check():
    p = Poset(2)
    roots = [((1, 3),), ((1, 1), (1, 2))]
    out = []
    for root in roots:
        x = p.index[root]
        lower = list(bits(p.down[x] & ~(1 << x) & ~1))
        assert p.rank[x] == 3
        assert not any((2, 0) in p.nodes[u] for u in lower)
        by_rank = {r: [u for u in lower if p.rank[u] == r] for r in [1, 2]}
        assert len(by_rank[1]) == len(by_rank[2]) == 2
        assert all(p.up[u] >> v & 1 for u in by_rank[1] for v in by_rank[2])
        # Each rank-two K is the reduced H_0 of two points, generated
        # by e_1-e_2. Its residue vector is (1,-1).
        matrix_a = [[1, 1], [-1, -1]]
        out.append(dict(top=root, open_interval=[p.nodes[u] for u in lower],
                        unaugmented_F_dimensions=[2, 2, 0], A=matrix_a,
                        unaugmented_middle_quotient='Z',
                        repaired_B=[[1, 1]], repaired_middle_quotient='0'))
    return out


if __name__ == '__main__':
    result = dict(small_checks=[check(a) for a in range(1, 6)],
                  endpoint_checks=endpoint_check())
    print(json.dumps(result, indent=2))
