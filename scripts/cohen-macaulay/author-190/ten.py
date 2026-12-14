import sys,json,os
sys.dont_write_bytecode=True
from audit import run
from topology import intparts
from a_homology import Complex
import resource
original_add=Complex.add
def guarded_add(self,*args):
    if self.next%1000==0 and resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>3_000_000_000:
        raise MemoryError('3 GB guard')
    return original_add(self,*args)
Complex.add=guarded_add
inherited={}
for filename in ['all185.jsonl','n10_rest185.jsonl','n10_hard185.jsonl']:
    for line in open('../REQ-/'+filename):
        d=json.loads(line);inherited[tuple(sorted(d['shape'],reverse=True))]={int(k):(v['rank'],tuple(v['torsion'])) for k,v in d['homology'].items()}
shapes=[tuple(map(int,s.split(','))) for s in sys.argv[1:]] if len(sys.argv)>1 else list(intparts(10))
for s in shapes:
    if min(s)<2 or os.path.exists('audit_'+'_'.join(map(str,s))+'.json'):continue
    assert s in inherited
    run(s,symmetry=True,inherited=inherited[s],pi_test=False)
