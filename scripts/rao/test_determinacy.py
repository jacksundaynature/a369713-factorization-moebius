"""Empirical test of Lemma O: the state signature depends only on the truncated pattern.
Random states (x, a); for each, random perturbations of its large coordinates that keep the pattern;
signatures must agree."""
import sys, random, smodel, local
Cd, Cs, N, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
random.seed(seed)
def make(shape, f, vals, s):
    if shape == 3:
        r1, g, h = vals; B = ((r1, 1), (r1+g, 1), (r1+g+h, 1))
    elif shape == 2:
        B = tuple(sorted([(vals[0], 2), (vals[1], 1)]))
    else:
        B = ((vals[0], 3),)
    x = (tuple(sorted(B)), f)
    w = sum(r for r, c in x[0]) + 2*f
    return x, w + s
def ok(x, a):
    return local.in_S(x, a)
tested = conflicts = 0
M = max(Cd, Cs) + 4
for t in range(N):
    shape = random.choice([3, 3, 3, 2, 1]); f = random.randint(0, 1)
    k = {3: 3, 2: 2, 1: 1}[shape]
    vals = [random.choice([random.randint(0, 3), random.randint(0, 3*M)]) for _ in range(k)]
    if shape == 1 and vals[0] == 0: vals[0] = 1
    s = random.choice([random.randint(0, 4), random.randint(0, 3*M)])
    x, a = make(shape, f, vals, s)
    if not ok(x, a): continue
    pat = local.pattern(x, a, Cd, Cs)
    sig = local.state_signature(x, a)
    for trial in range(6):
        vals2 = [v + random.choice([0, 0, 1, 2, 5, 11]) for v in vals]
        s2 = s + random.choice([0, 0, 1, 3, 7])
        x2, a2 = make(shape, f, vals2, s2)
        if not ok(x2, a2) or local.pattern(x2, a2, Cd, Cs) != pat: continue
        tested += 1
        if local.state_signature(x2, a2) != sig:
            conflicts += 1
            if conflicts <= 5: print('CONFLICT', smodel.name(x), 'a', a, ' vs ', smodel.name(x2), 'a', a2)
print('Cd', Cd, 'Cs', Cs, 'pairs tested', tested, 'conflicts', conflicts)
