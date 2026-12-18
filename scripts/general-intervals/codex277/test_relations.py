import unittest
try:
    import relations as q
except ImportError:
    q=None
class RelationTests(unittest.TestCase):
    def test_present(self): self.assertIsNotNone(q,'relation enumerator is not implemented')
    @unittest.skipIf(q is None,'absent')
    def test_positive_cone(self):
        self.assertIsNone(q.witness(q.rref(((1,-1),)),2,4))
        x=q.witness(q.rref(((1,1,-1),)),3,6)
        self.assertIsNotNone(x)
        self.assertLess(0,x[0]);self.assertLess(x[0],x[1]);self.assertLess(x[1],x[2])
        self.assertEqual(x[0]+x[1],x[2])
    @unittest.skipIf(q is None,'absent')
    def test_gluing(self):
        from engine import Pair,isomorphism
        p=Pair((1,1,3,3,5),(6,7))
        self.assertIsNotNone(isomorphism(q.decorated(p),q.decorated(p)))
        # Types B and C of 9.13, with their different color patterns.
        a=Pair((12,12,13,14,15),(27,39))
        b=Pair((13,14,14,15,17),(28,45))
        self.assertEqual(len(a.realizations),2)
        self.assertEqual(len(b.realizations),2)
        self.assertIsNotNone(isomorphism(q.decorated(a),q.decorated(b)))
if __name__=='__main__':unittest.main()
