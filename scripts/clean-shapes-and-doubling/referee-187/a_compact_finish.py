import json,sys,sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
for key in sys.argv[1:]:
 data=json.load(open('a_poset_'+key+'.json')); records=[]
 for d,n in enumerate(data['result']['fvector']):
  rec=json.load(open('a_compact_'+key+'_'+str(d)+'.json'));cols=rec.pop('residual');rs=sorted({r for c in cols for r,v in c});ri={r:i for i,r in enumerate(rs)};mat=sp.zeros(len(rs),len(cols))
  for j,c in enumerate(cols):
   for r,v in c:mat[ri[r],j]=v
  s=smith_normal_form(mat,domain=ZZ);diag=[abs(int(s[i,i])) for i in range(min(s.shape)) if s[i,i]]
  rec['rank']=rec['unit_pivots']+len(diag);rec['torsion']=[v for v in diag if v>1];rec['residual_shape']=list(mat.shape);rec['residual_nonzero_smith']=diag
  records.append(rec)
 h={}
 for d,n in enumerate(data['result']['fvector']):
  rank=n-records[d]['rank']-(records[d+1]['rank'] if d+1<len(records) else 0);tor=records[d+1]['torsion'] if d+1<len(records) else []
  if rank or tor:h[str(d)]=dict(rank=rank,torsion=tor)
 assert h==json.load(open('a_homology_filtered_'+key+'.json'))['homology']
 out=dict(shape=data['result']['shape'],fvector=data['result']['fvector'],homology=h,matrices=records)
 json.dump(out,open('a_plain_'+key+'.json','w'));print(json.dumps(out))
