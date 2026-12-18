import unittest
from collections import Counter
import engine
class MitmTests(unittest.TestCase):
 def test_candidates(self):
  self.assertTrue(hasattr(engine,'sum_candidates'),'meet-in-middle generator is absent')
  for w in [(1,1,2,3,5),(2,4,4,7,8),(1,2,3,4,5,6)]:
   vals=sorted(set(w));targets=range(1,sum(w)+1)
   got=engine.sum_candidates(w,targets)
   for t in targets:
    self.assertEqual({g for cs,g in got[t]},{s for s in engine.subsets(w) if sum(s)==t})
if __name__=='__main__':unittest.main()
