from repl2 import *
A=Diag((16,)*4+(27,)*6+(38,),(54,54,75,81))
for G,Q in repl(A): print(G,Q.W,Q.y,len(Q.D))
print('groups and sums',[(g,sum(g)) for g in sorted(A.M)])
