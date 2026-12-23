"""Exact check of the labelled 3+2+2 case of REQ-353, using Python 3.9+."""
from collections import Counter
from itertools import combinations
from math import gcd

W = tuple(range(7))
original = ((0, 1, 2), (3, 4), (5, 6))  # value at position 0 equals 1+2


def row(A, B=()):
    return tuple(int(i in A) - int(i in B) for i in W)


target = row((1, 2), (0,))


# A basis is a tuple of (pivot column, primitive row), in reduced echelon
# form except that each positive pivot need not be 1.
def reduce_row(x, basis):
    for i, r in basis:
        if x[i]:
            x = tuple(r[i]*a - x[i]*b for a, b in zip(x, r))
    return x


def primitive(x):
    j = next(j for j, a in enumerate(x) if a)
    d = gcd(*x)
    if x[j] < 0:
        d = -d
    return j, tuple(a // d for a in x)


def span(basis, rows):
    for x in rows:
        y = reduce_row(x, basis)
        if any(y):
            v = primitive(y)
            basis = tuple(sorted([v] + [
                primitive(reduce_row(r, (v,))) if r[v[0]] else (j, r)
                for j, r in basis]))
    return basis


def join(S, E):
    return span(S, (r for _, r in E))


def assignments():
    for i in range(3):
        for triple in combinations(W, 3):
            rest = tuple(j for j in W if j not in triple)
            for pair in combinations(rest, 2):
                R = [pair, tuple(j for j in rest if j not in pair)]
                R.insert(i, triple)
                yield tuple(R)


def forbidden(X):
    # Any sum of >=2 positions in X equal to a value i must have
    # exactly i as the remaining position of X, by Theorem 1.1(ii).
    for k in range(2, len(X)+1):
        for H in combinations(X, k):
            for i in W:
                if i not in H and set(X) != set(H) | {i}:
                    yield row(H, (i,))


def forced(S, rows):
    return any(not any(reduce_row(x, S)) for x in rows)


def run():
    Rlist = [(R, span((), (row(X, Y) for X, Y in zip(R, original))))
             for R in assignments()]
    systems = {E for R, E in Rlist}
    systems.update(span((), [row((i,), (j,))]) for i, j in combinations(W, 2))
    systems.discard(())
    base = span((), [target])
    bad = [row((i,), (0,)) for i in W if i]
    bad += [r for X in original for r in forbidden(X)]
    bad += [row(H) for k in range(1, 8) for H in combinations(W, k)]
    good = [E for E in systems if not forced(join(base, E), bad)]
    # The target has coefficient sum 1, so at least one nonhomogeneous
    # system must occur in a counterexample.
    states = {join(base, E) for E in good if any(sum(r) for _, r in E)}
    print('assignments, nonzero systems, retained systems, seeds:',
          len(Rlist), len(systems), len(good), len(states))
    queue = list(states)
    counts = Counter()
    while queue:
        S = queue.pop()
        A = ()
        for E in good:
            U = join(S, E)
            if U == S:
                A = join(A, E)
            elif U not in states and not forced(U, bad):
                states.add(U)
                queue.append(U)
        if any(reduce_row(target, A)):
            counts['target outside span'] += 1
            continue
        classes = {X for R, E in Rlist if join(S, E) == S for X in R}
        if any(1 in X and 2 in X and X != original[0] for X in classes):
            counts['wrong class for positions 1,2'] += 1
        elif forced(S, (r for X in classes for r in forbidden(X))):
            counts['other forbidden equality'] += 1
        else:
            raise AssertionError(('Unresolved subspace', S))
    print('states by dimension:', sorted(Counter(map(len, states)).items()))
    print('total:', len(states))
    for k, v in sorted(counts.items()):
        print(k, v)


if __name__ == '__main__':
    run()
