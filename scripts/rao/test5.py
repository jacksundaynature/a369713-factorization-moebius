import sys, smodel, numpy as np
from whitney import Whitney
a = int(sys.argv[1]); W = Whitney(a, 32003)
T = smodel.U(a)
print(W.dimK(T), W.complex_below(T))
R = W.rk[T]
dims = {}
for y in W.E:
    if W.rk[y] < R: dims[W.rk[y]] = dims.get(W.rk[y], 0) + W.dimK(y)
print(dims)
# euler check vs dimK: sum (-1)^j dims
print(sum((-1)**j * d for j, d in dims.items()))
