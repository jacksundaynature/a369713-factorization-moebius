"""Capture the residual integer matrix before the slow library SNF call."""
import signal, resource
signal.alarm(180)
import sympy.matrices.normalforms as nf
from topology import *
class Captured(Exception): pass
def capture(M,domain=None):
 data={'rows':M.rows,'cols':M.cols,'matrix':[[int(M[i,j]) for j in range(M.cols)] for i in range(M.rows)]}
 open('residual_2222.json','w').write(json.dumps(data)+'\n')
 print('captured',M.shape,'maxabs',max(abs(v) for row in data['matrix'] for v in row),flush=True)
 raise Captured
nf.smith_normal_form=capture
start=time.monotonic();P=Poset(bottom((2,2,2,2)))
try:simplicial_homology(P,P.interval(0,P.top))
except Captured:pass
print('seconds',time.monotonic()-start,'maxrss_bytes',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,dict(RAW_STATS),flush=True)
