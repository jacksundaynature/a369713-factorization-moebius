import unittest
try:
    import engine as e
except ImportError:
    e = None

class EngineTests(unittest.TestCase):
    def test_engine_exists(self):
        self.assertIsNotNone(e, 'independent engine has not been implemented')
    @unittest.skipIf(e is None, 'engine absent')
    def test_examples(self):
        for w,y,rho,profile in [
            ((1,1,3,3,5),(6,7),2,(1,4,5,1)),
            ((3,4,4,4,5),(8,12),2,(1,4,5,1)),
            ((1,2,3,4,4,6,6),(5,7,14),2,(1,8,12,7,1)),
            ((1,1,1),(3,),1,(1,1,1)),
            ((1,1,1,1),(2,2),1,(1,1,1))]:
            p=e.Pair(w,y)
            self.assertEqual(len(p.realizations),rho)
            self.assertTrue(p.sumfree)
            self.assertEqual(p.poset().profile,profile)
    @unittest.skipIf(e is None, 'engine absent')
    def test_iso_actual(self):
        a=e.Pair((1,1,3,3,5),(6,7)).poset()
        b=e.Pair((3,4,4,4,5),(8,12)).poset()
        self.assertIsNone(e.isomorphism(a,b))
        c=e.Pair((2,2,6,6,10),(12,14)).poset()
        self.assertIsNotNone(e.isomorphism(a,c))
    @unittest.skipIf(e is None, 'engine absent')
    def test_c3_and_fibers(self):
        p=e.Pair((38,38,40,43,70,76,77,114,116,116,116,118,119,155),(154,194,234,306,348))
        self.assertEqual(len(p.realizations),1)
        self.assertEqual(p.conditions((116,116,116)),(True,True,False))
        q=p.replace((116,116,116))
        self.assertEqual(len(q.realizations),2)
        self.assertEqual(len(p.poset().nodes),900)
        self.assertEqual(len(q.poset().nodes),1797)
        self.assertEqual(len(q.families()),sum(n*c for n,c in q.fiber_profile()))

if __name__=='__main__': unittest.main()

class RefinementRegression(unittest.TestCase):
    def test_stable_but_incompatible_colored_graphs(self):
        a=e.Poset(range(4),[set(),set(),{0},{1}],[0,0,1,1],[0,1,2,3])
        b=e.Poset(range(4),[set(),set(),{1},{0}],[0,0,1,1],[0,1,2,3])
        self.assertIsNone(e.isomorphism(a,b))

class SeparationRegression(unittest.TestCase):
    def test_c3_checks_other_classes_even_when_c1_fails(self):
        p=e.Pair((1,)*6,(3,3))
        self.assertEqual(p.conditions((1,1,1)),(False,True,False))
