"""Behavioral validation against independent exact vertex enumeration."""
import itertools
import random
import unittest
from fractions import Fraction as Q
from exact import infeasible, Oracle, Aff, Undecided
import concrete176 as C
from universal import Local
from certify import refute
from proofcheck import verify,verify_query,domain,counterconditions


def polygon_feasible(rows):
    for a,b in itertools.combinations(rows,2):
        det = a[0]*b[1]-a[1]*b[0]
        if not det:
            continue
        x = Q(a[1]*b[2]-a[2]*b[1],det)
        y = Q(a[2]*b[0]-a[0]*b[2],det)
        if all(r[0]*x+r[1]*y+r[2] >= 0 for r in rows):
            return True
    return False


class Tests(unittest.TestCase):
    def test_fm_against_vertices(self):
        rng = random.Random(181)
        for _ in range(2000):
            # The square ensures a nonempty feasible set has a vertex.
            rows = [(1,0,7),(-1,0,7),(0,1,7),(0,-1,7)]
            rows += [tuple(rng.randint(-5,5) for _ in range(3)) for j in range(7)]
            self.assertEqual(infeasible(rows),not polygon_feasible(rows),rows)

    def test_unbounded_and_fractional_domains(self):
        self.assertFalse(infeasible([(1,0),(1,-3)]))
        self.assertTrue(infeasible([(1,-3),(-1,2)]))
        self.assertFalse(infeasible([(2,-1),(-2,1)]))
        self.assertFalse(infeasible([]))
        self.assertTrue(infeasible([(0,-1)]))

    def test_saturation_is_not_equality(self):
        o = Oracle((1,0,(4,6)),(4,6))
        r = Aff(o,(1,0,0))
        self.assertTrue(r >= 4)
        self.assertFalse(r == 3)
        with self.assertRaises(Undecided):
            r == 4
        with self.assertRaises(Undecided):
            r <= 5

    def test_no_numeric_escape(self):
        o = Oracle((1,0,(4,6)),(4,6))
        r = Aff(o,(1,0,0))
        for operation in (bool,int,float,hash):
            with self.assertRaises(TypeError):
                operation(r)
        with self.assertRaises(TypeError):
            [1,2][r]

    def test_certificate_mutations(self):
        t = (1,0,(4,6))
        q = ('ge',(1,0,-4),True)
        rows = domain(t)+counterconditions(*q)[0]
        proof = refute(rows)
        self.assertTrue(verify(rows,proof))
        self.assertEqual(verify_query(t,q,[proof]),1)
        with self.assertRaises(AssertionError):
            verify(rows,(0,)*len(rows))
        with self.assertRaises(AssertionError):
            verify(rows,(-1,)+proof[1:])
        with self.assertRaises(AssertionError):
            verify_query(t,('ge',(1,0,-4),False),[proof])

    def test_all_small_states(self):
        types = {}
        count = 0
        for a in range(1,8):
            for x in C.enumerate_elements(a):
                if C.near_top(x,a):
                    continue
                t = C.type_of(x,a)
                if t not in types:
                    rs = [r for r,c in C.slots(x)]
                    p = (rs[0],rs[1]-rs[0],rs[2]-rs[1],a-C.weight(x)) if len(rs)==3 else tuple(rs)+(a-C.weight(x),)
                    types[t] = Local(Oracle(t,p)).signature()
                self.assertEqual(types[t],C.local_data(x,a)['signature'],(x,a))
                count += 1
        print('SMALL STATES',count,'TYPES',len(types),flush=True)


if __name__ == '__main__':
    unittest.main(verbosity=2)
