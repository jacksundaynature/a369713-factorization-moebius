# test every pair in each nontrivial iso class of q3f9 for a type-I isomorphism
import ast, sys, time
from typeI import *
t0 = time.time()
def blocks(f):
    if f[0] == 'V': return [tuple(f[1])]
    return [tuple(b) for b in f[1]]
def pad(xs):
    d = max(len(b) for b in xs); return [tuple(b) + (0,) * (d - len(b)) for b in xs]
cls = []
for line in open('../REQ-257/q3f9.txt'):
    if line[0].isdigit() and '[' in line:
        n, rest = line.split(' ', 1); cls.append((int(n), ast.literal_eval(rest)))
for n, c in cls:
    out = []
    for i in range(len(c)):
        for j in range(i + 1, len(c)):
            x, y = blocks(c[i]), blocks(c[j])
            d = max(len(x[0]), len(y[0])); x = [b + (0,) * (d - len(b)) for b in x]; y = [b + (0,) * (d - len(b)) for b in y]
            psi = find_psi(x, y)
            out.append((i, j, psi is not None))
            if psi is not None:
                print('  I', n, c[i], '<->', c[j]); print('     psi:', {k: v for k, v in psi.items()})
            else:
                print('  NOT-I', n, c[i], '<->', c[j])
print('time %.1f' % (time.time() - t0))
