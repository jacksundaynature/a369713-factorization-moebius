"""Re-read exported matrices and verify exact integral outcomes independently of rank inference."""
import json,glob,hashlib,collections
from bcomp_exact import Complex,chains,verify_d2,smith
from bcomp_count import poset
from math import factorial
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
records=[json.loads(l) for l in open('bcomp_verified_results.jsonl')]
case_records=[d for d in records if 'shape' in d]
for d in case_records:
 label='_'.join(map(str,d['shape'])) if isinstance(d['shape'],list) else d['shape']
 for k,m in d['connecting'].items():
  p='bcomp_map_'+label+'_'+k+'.json';saved=json.load(open(p))
  A=Matrix(saved['rows'],saved['cols'],lambda i,j:saved['columns'][j].get(str(i),0))
  S=smith_normal_form(A,domain=ZZ)
  diag=[abs(int(S[i,i])) for i in range(min(S.shape)) if S[i,i]]
  assert diag==m['smith']
  assert A.cols-len(diag)==m['kernel_free']
  assert A.rows-len(diag)==m['cokernel_free']
  assert [x for x in diag if x>1]==m['cokernel_torsion']
a=(1,0,0);b=(0,1,0);c=(1,1,0);w=(0,0,1)
pointed=[]
for label,U in [('abc',[a,b,c]),('aabc',[a,a,b,c]),('aabbc',[a,a,b,b,c])]:
 W=U+[w];P,up=poset(W);chs=chains(up,range(1,len(P)-1));d2=verify_d2(chs);C=Complex(chs).run()
 N=factorial(len(U))
 for count in collections.Counter(U).values():N//=factorial(count)
 assert C.groups=={len(W)-3:{'free':N,'torsion':[]}}
 pointed.append({'label':label,'W':W,'poset_size':len(P),'homology':C.groups,'d2_checked_cells':d2})
result={'matrix_files_rechecked':len(case_records),'ordinary_cases':16,'general_double_W_cases':3,'endpoints':2,'d2_checked_cells':sum(d['d2_checked_cells'] for d in case_records),'pointed_additive_cases':pointed,'largest_rss_bytes':max(d['maxrss'] for d in case_records),'max_case_seconds':max(d['seconds'] for d in case_records)}
result['sha256']={p:hashlib.sha256(open(p,'rb').read()).hexdigest() for p in sorted(glob.glob('bcomp_*.py')+glob.glob('bcomp_map_*.json')+['bcomp_verified_results.jsonl','bcomp_projection_validation.json','bcomp_report.md'])}
json.dump(result,open('bcomp_validation.json','w'),indent=2)
print(json.dumps({k:v for k,v in result.items() if k!='sha256'}))
