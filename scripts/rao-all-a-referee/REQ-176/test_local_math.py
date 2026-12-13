"""Behavioral tests derived from the mathematical definitions."""
import unittest
import local_math as L


class LocalTests(unittest.TestCase):
    def test_bottom_moves_and_support(self):
        x = L.element([(0, 1)] * 3, 0)
        self.assertEqual([d for d, _, _ in L.moves_at(x, 2)],
                         [('R', 0), ('F',), ('M', 0, 1)])
        self.assertFalse(L.valid(L.element([(1, 1), (1, 1), (0, 1)], 0), 2))
        self.assertFalse(L.valid(L.element([(0, 3)], 0), 2))

    def test_flag_absorption(self):
        x = L.element([(0, 2), (0, 1)], 1)
        self.assertTrue(L.leq(x, L.element([(2, 2), (0, 1)], 0)))
        self.assertFalse(L.leq(x, L.element([(1, 2), (1, 1)], 0)))

    def test_role_swap_candidate(self):
        u = L.element([(0, 1), (0, 1), (7, 1)], 0)
        v = L.element([(6, 2), (0, 1)], 0)
        c = L.element([(6, 2), (7, 1)], 0)
        self.assertIn(c, L.candidates(u, v, 13))

    def test_absorption_reorders_across_both_other_slots(self):
        x = L.element([(2, 1), (2, 1), (3, 1)], 1)
        tr = L.transition(x, 15)
        row = next(row for row in tr[1] if row[0] == ('A', 0))
        self.assertEqual(row[3], (('R', 2), ('R', 0), ('R', 1), ('F',),
                                  ('M', 0, 2), ('M', 1, 2), ('M', 0, 1)))

    def test_merge_child_type_truncates_known_sum(self):
        x = L.element([(3, 1)] * 3, 0)
        child = next(z for d, r, z in L.moves_at(x, 12) if d == ('M', 0, 1))
        self.assertEqual(L.type_of(child, 12), (2, 0, (4, 3, 3)))

    def test_absorption_then_red_addition_has_offset_three(self):
        x = L.element([(2, 1), (5, 1), (8, 1)], 1)
        first = next(rel for d, rel, z in L.moves_at(x, 30) if d == ('A', 0))
        second = next(rel for d, rel, z in L.moves_at(x, 30, first) if d == ('R', 0))
        self.assertEqual(second[0][0], ((0,), 3))

    def test_small_posets(self):
        for a in range(1, 6):
            es = L.enumerate_elements(a)
            above = {x: {y for y in es if x != y and L.leq(x, y)} for x in es}
            for x in es:
                brute = {y for y in above[x] if not any(y in above[z] for z in above[x])}
                moves = {y for _, _, y in L.moves_at(x, a)}
                self.assertEqual(brute, moves, (a, x))
                for y in moves:
                    self.assertEqual(L.rank(y), L.rank(x) + 1)
                for u in moves:
                    for v in moves:
                        if u == v:
                            continue
                        cs = L.candidates(u, v, a)
                        self.assertTrue(all(L.leq(u, c) and L.leq(v, c) for c in cs))
                        for y in above[u] & above[v]:
                            self.assertTrue(any(L.leq(c, y) for c in cs), (a, x, u, v, y))


if __name__ == '__main__':
    unittest.main()
