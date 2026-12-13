"""Linear-form 'local type' of an element of S_infinity relative to a."""
import itertools
import os
C = int(os.environ.get("FTC", "7"))
def trunc(v, lo=-C, hi=C): return max(lo, min(hi, v))
def ltype(x, a, C=C):
    B, f = x
    rs = [r for r, c in B]; cs = [c for r, c in B]
    forms = []
    for eps in itertools.product((-1, 0, 1), repeat=len(rs)):
        if not any(eps): continue
        forms.append(max(-C, min(C, sum(e*r for e, r in zip(eps, rs)))))
    return (tuple(cs), f, tuple(forms), min(C, a - sum(rs) - 2*f))
