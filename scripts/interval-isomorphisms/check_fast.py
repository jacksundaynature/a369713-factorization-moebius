import sys, pickle
from lib import *
reps = pickle.load(open('../REQ-257/reps9.pkl', 'rb'))
F = sorted({f for key in reps for f in key if f[0] == 'C' and sum(map(sum, f[1])) <= int(sys.argv[1])})
bad = 0
for f in F:
    x = [tuple(b) for b in f[1]]
    A, B = lower_pos(x), FastPos(x)
    if A.elems != B.elems or [sorted(u) for u in A.up] != [sorted(u) for u in B.up]: bad += 1
print('components', len(F), 'FastPos != lower_pos:', bad)
