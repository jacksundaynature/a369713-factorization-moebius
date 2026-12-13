"""Confirm that exhaustive small-poset tests detect candidate omissions."""
import io
import unittest
import local_math as L
from test_local_math import LocalTests


original = L.lower_vectors


def omit_absorption_destinations(x, shape, target_flag):
    if not x[1]:
        return original(x, shape, target_flag)
    if not target_flag:
        return set()
    return {tuple(sum(x[0][i][0] for i, dest in enumerate(mapping) if dest == j)
                  for j in range(len(shape)))
            for mapping in L.maps(tuple(c for r, c in x[0]), shape)}


try:
    L.lower_vectors = omit_absorption_destinations
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output, verbosity=2).run(
        unittest.TestSuite([LocalTests('test_small_posets')]))
    print(output.getvalue())
    assert len(result.failures) == 1 and not result.errors, 'Candidate mutation escaped detection'
finally:
    L.lower_vectors = original

control = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite([LocalTests('test_small_posets')]))
assert control.wasSuccessful()
print('PASS: candidate omission detected; restored control passes')
