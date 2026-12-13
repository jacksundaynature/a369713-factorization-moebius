import smodel
from whitney import Whitney
W = Whitney(20, 32003)
print([W.dimK(smodel.U(a)) for a in range(1, 21)])
for s in range(12, 21):
    print(s, [W.dimK(smodel.J(s-l, l)) for l in range(s+1)])
