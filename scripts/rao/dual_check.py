import sys
from poset import multiset_partitions, leq_V, in_S
from rao_generic import generic_rao
a, b = int(sys.argv[1]), int(sys.argv[2])
E = [x for x in multiset_partitions(a, b) if in_S(x)]
bot = tuple(sorted([(1, 0)]*a + [(0, 1)]*b)); top = ((a, b),)
r = generic_rao(E, lambda x, y: leq_V(y, x), lambda x: len(x), top, bot)
print('dual of S', a, b, 'RAO' if r is not None else 'NO RAO')
