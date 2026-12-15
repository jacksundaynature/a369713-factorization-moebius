"""Definition-level computation of M(lambda) = mu_{V_lambda}(0hat, 1hat).

Elements of V_lambda: multisets of nonzero vectors in N^d summing to lambda.
Order: u <= v iff u is obtained from v by repeatedly splitting a block into two
nonzero parts (equivalently, v is a grouping of u).  We build the elements by
splitting from the top, take down-sets as bitsets, and apply
mu(0,v) = -sum_{u<v} mu(0,u) directly.  Standard library only.
"""
import sys, itertools, json


def splits(vec):
    """unordered pairs {x,y} of nonzero vectors with x+y=vec"""
    ranges = [range(c + 1) for c in vec]
    out = set()
    for x in itertools.product(*ranges):
        y = tuple(c - a for c, a in zip(vec, x))
        if any(x) and any(y):
            out.add(tuple(sorted((x, y))))
    return out


def elements(lam):
    top = (tuple(lam),)
    seen = {top}
    stack = [top]
    children = {}
    while stack:
        v = stack.pop()
        ch = set()
        for B in set(v):
            rest = list(v)
            rest.remove(B)
            for x, y in splits(B):
                u = tuple(sorted(rest + [x, y]))
                ch.add(u)
        children[v] = ch
        for u in ch:
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return seen, children


def total_mu(lam):
    lam = tuple(lam)
    els, children = elements(lam)
    order = sorted(els, key=len, reverse=True)  # finer first (more blocks)
    idx = {v: i for i, v in enumerate(order)}
    down = {}
    mu = [0] * len(order)
    for v in order:
        i = idx[v]
        bits = 1 << i
        for u in children[v]:
            bits |= down[u]
        down[v] = bits
        if not children[v]:
            mu[i] = 1
        else:
            s = 0
            b = bits & ~(1 << i)
            while b:
                low = b & -b
                s += mu[low.bit_length() - 1]
                b ^= low
            mu[i] = -s
    return mu[idx[(lam,)]], len(order)


if __name__ == "__main__":
    lam = tuple(int(x) for x in sys.argv[1:])
    print(json.dumps({"shape": lam, "M": total_mu(lam)[0], "size": total_mu(lam)[1]}))
