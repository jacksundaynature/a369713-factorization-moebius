import itertools
def parts(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0: yield (); return
    for k in range(min(n, maxp), 0, -1):
        for p in parts(n-k, k): yield (k,) + p
def sums(p):
    s = {0}
    for x in p: s |= {y + x for y in s}
    return s
def ell(k, e):
    best = 0; arg = []
    for i in range(e+1):
        for p in parts(i):
            if k in sums(p):
                continue
            if len(p) > best: best = len(p); arg = [p]
            elif len(p) == best: arg.append(p)
    return best, arg
for e in range(3, 13):
    row = []
    for k in range(1, e):
        if 2*k <= e+1:
            b, a = ell(k, e); row.append((k, e-b, a[:4]))
    print(e, row)
