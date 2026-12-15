# C(lambda) via covers = two-block merges (verified against the definitional Hasse diagram for mass<=8 in poset.py)
import sys, json
sys.setrecursionlimit(100000)
def vadd(a,b): return tuple(x+y for x,y in zip(a,b))
def C(lam):
    r = len(lam); units = []
    for c,m in enumerate(lam):
        units += [tuple(1 if i==c else 0 for i in range(r))]*m
    memo = {}
    def f(x):
        if len(x) == 1: return 1
        v = memo.get(x)
        if v is not None: return v
        res = set()
        L = len(x)
        for i in range(L):
            if i and x[i] == x[i-1]: pass
            for j in range(i+1, L):
                res.add(tuple(sorted(x[:i] + x[i+1:j] + x[j+1:] + (vadd(x[i], x[j]),))))
        s = sum(f(y) for y in res)
        memo[x] = s
        return s
    return f(tuple(sorted(units)))
if __name__ == "__main__":
    for arg in sys.argv[1:]:
        lam = tuple(int(a) for a in arg.split(','))
        print(json.dumps(dict(lam=lam, C=C(lam))), flush=True)
