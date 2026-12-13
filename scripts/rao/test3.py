import sys, smodel
from whitney import Whitney
a = int(sys.argv[1]); p = int(sys.argv[2])
W = Whitney(a, p)
T = smodel.U(a)
print('global dimK', W.dimK(T))
# Q_{k,l}
for s in range(2, a+1):
    row = []
    for l in range(0, s+1):
        row.append(W.dimK(smodel.J(s-l, l)))
    print('a=%d Q ranks by l:' % s, row)
