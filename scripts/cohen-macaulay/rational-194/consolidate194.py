"""Replay retained assertions, independent Mobius checks, and artifact hashes."""
import sys,json,hashlib,glob,time,resource
sys.dont_write_bytecode=True
from homology194 import from_squarefree_top
from topology import bits
start=time.monotonic();mus={}
for m in range(3,7):
    P,ps=from_squarefree_top(m);mu=[1]
    for i in range(1,P.N):mu.append(-sum(mu[j] for j in bits(P.down[i]^(1<<i))))
    a=json.load(open('L_'+str(m)+'.json'))
    e=sum((-1)**int(d)*h['rank'] for d,h in a['homology'].items())
    assert e==mu[-1]==a['predicted_top'];mus[m]=mu[-1]
    print('MOBIUS',m,mu[-1],flush=True)
c=json.load(open('classification_verification.json'));assert len(c['positives'])==5 and len(c['negatives'])==5
for p in c['positives']:
    a=json.load(open('audit_'+'_'.join(map(str,p['shape']))+'.json'))
    assert a['intervals']==p['intervals']
    assert all(h[0]==0 for b in a['bad'] for d,h in b['H'].items() if int(d)<b['rank']-2)
    assert set(a['torsion_orders'])<={2}
for n in c['negatives']:
    assert any(int(d)<n['rank']-2 and h['rank'] for d,h in n['homology'].items())
comp=json.load(open('comparison_verification.json'))+[json.load(open('comparison4_verification.json'))]
summary={'status':'PASS','classification_positive_intervals':sum(p['intervals'] for p in c['positives']),'comparison_intervals':sum(p['intervals'] for p in comp),'comparison_kernel_generators':sum(p['kernel_generators'] for p in comp),'independent_mobius':mus,'seconds':time.monotonic()-start,'peak_rss_bytes':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
paths=sorted(p for p in glob.glob('*.py')+glob.glob('*.json')+glob.glob('*.log') if p!='verification194.json')
summary['sha256']={p:hashlib.sha256(open(p,'rb').read()).hexdigest() for p in paths}
json.dump(summary,open('verification194.json','w'),indent=2)
print(json.dumps({k:v for k,v in summary.items() if k!='sha256'}),flush=True)
