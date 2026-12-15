# Independent script enumeration (pure part) for lambda=(lam',1^j), with orbit factor from the
# referee's version of the lemma: Stab(X_0..X_t) fixes every non-atom block and permutes unmerged
# same-colour atoms arbitrarily. Hence factor for a step = number of choices of non-atom blocks.
import sys, json
from math import comb
from functools import lru_cache
from fractions import Fraction
def vadd(a,b): return tuple(x+y for x,y in zip(a,b))
def is_atom(v): return sum(v) == 1

def scripts(lamp):
    r = len(lamp); units = []
    for c,m in enumerate(lamp): units += [tuple(1 if i==c else 0 for i in range(r))]*m
    start = tuple(sorted(units)); out = []
    def rec(x, w, orb):
        if not x:
            out.append((''.join(w), orb)); return
        cnt = {}
        for v in x: cnt[v] = cnt.get(v,0)+1
        vs = sorted(cnt)
        # absorptions
        for u in vs:
            y = list(x); y.remove(u)
            f = 1 if is_atom(u) else cnt[u]
            rec(tuple(y), w+['a'], orb*f)
        # merges
        for a in range(len(vs)):
            for b in range(a, len(vs)):
                u, v = vs[a], vs[b]
                if u == v and cnt[u] < 2: continue
                y = list(x); y.remove(u); y.remove(v); y.append(vadd(u,v)); y = tuple(sorted(y))
                if u == v: f = 1 if is_atom(u) else comb(cnt[u], 2)
                else: f = (1 if is_atom(u) else cnt[u]) * (1 if is_atom(v) else cnt[v])
                rec(y, w+['m'], orb*f)
    rec(start, [], 1)
    return out

def T(w, j):
    k = len(w)
    @lru_cache(None)
    def f(i, upper):
        if i == k: return 1
        return sum((l if w[i]=='a' else 1) * f(i+1, l) for l in range(1, upper+1))
    return f(0, j)

def M(n):
    r = 1
    for l in range(2, n+1): r *= l*(l-1)//2
    return r

if __name__ == "__main__":
    for arg in sys.argv[1:]:
        lamp = tuple(int(a) for a in arg.split(','))
        S = scripts(lamp)
        k = sum(lamp)
        nd = sum(1 for _, o in S if o > 1)
        print(arg, 'scripts', len(S), 'orb>1', nd, 'orb values', sorted(set(o for _, o in S)), 'defect types', sorted(w for w, o in S if o > 1))
        res = []
        for j in range(1, 2*k+6):
            Cj = M(j)*sum(T(w, j) for w, _ in S)
            Oj = M(j)*sum(o*T(w, j) for w, o in S)
            n = j + k
            from math import factorial
            target = Fraction(factorial(n)*factorial(n-3), 15*2**(n-1))
            res.append(dict(j=j, n=n, C=Cj, O=Oj, OmC=Oj-Cj, formula_ok=(Oj-Cj == target)))
        print(json.dumps(res))
