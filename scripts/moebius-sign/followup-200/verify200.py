"""Coverage/arithmetic consolidation; does not replace mathematical proof review."""
import csv,json,pathlib,hashlib,sys,bisect,itertools
root=pathlib.Path(__file__).resolve().parent
names=['a_6_4_2_2_2.json','as_4_4_4_2_2.json','as_5_4_3_2_2.json','as_7_2_2_2_2_2.json','bd_5_4_4_2_2.json','as_3_3_2_2_2_2.json']
def rank_inventory(shape):
 n=sum(shape);base=[];M=1
 for x in shape:base.append(M);M*=x+1
 digits=[tuple(i//b%(x+1) for b,x in zip(base,shape)) for i in range(M)]
 dp=[[0]*(n+1) for _ in range(M)];dp[0][0]=1
 for block in range(1,M):
  b=digits[block]
  for src in range(M-block):
   if any(a+c>x for a,c,x in zip(digits[src],b,shape)):continue
   old=dp[src];target=dp[src+block]
   for k in range(n):
    if old[k]:target[k+1]+=old[k]
 return dp[M-1]

rows=[]
for name in names:
 p=root/name
 if not p.exists():
  if '--partial' in sys.argv:continue
  raise AssertionError('Missing complete result: '+name)
 a=json.loads(p.read_text());inventory=rank_inventory(a['shape']);bounds=[];total=0
 for k in range(len(inventory)-1,0,-1):
  total+=inventory[k];bounds.append(total)
 assert total==a['N']
 n=pairs=ev=badA=zeroA=badB=zeroB=0;prev=-1;rank_orbits=[0]*len(inventory)
 with open(str(p)+'.columns.tsv') as f:
  for row in csv.DictReader(f,delimiter='\t'):
   v,w,d,b,ba,za=(int(row[k]) for k in ['id','orbit','ideal','bottom_mu','bad_A','zero_A'])
   assert v>prev and d<=v;length=len(inventory)-1-bisect.bisect_right(bounds,v);rank=len(inventory)-1-length;rank_orbits[length]+=w
   assert b*((-1)**rank)>=0
   prev=v;n+=w;pairs+=w*d;ev+=d;badA+=w*ba;zeroA+=w*za
   if v and not b:zeroB+=w
 assert rank_orbits==inventory
 assert n==a['N'] and pairs==a['pairs'] and ev==a['evaluated']
 assert badA==a['badA'] and zeroA==a['zeroA'] and zeroB==a['zeroB']
 assert a['badB']==0
 if a['mode']=='all':assert a['badA']==0
 if 'segments' in a:
  for segment in a['segments']:
   assert segment.get('seconds',segment.get('run_time_limit_seconds',0))<1200
   assert segment.get('rss',segment.get('memory_guard_bytes',0))<4_000_000_000
 else:assert a['rss']<4_000_000_000 and a['seconds']<1200
 rows.append(a)
for name in ['orbit_validation.json','independent_validation.json','structural_validation.json','split_corrections.json','inherited_replay.json','correction_chain_counts.json','template_counts.json','template_validation.json','obstruction_replay.json']:
 assert (root/name).exists(),name
x=json.loads((root/'split_corrections.json').read_text())
assert [(a['mu'],a['quotient_euler'],a['correction']) for a in x]==[(5,-53,58),(1,-3,4),(1,-1,2)]
for a in x:
 assert sum(a['rank_counts'].values())==a['N'] and sum(a['rank_sums'].values())==0
 assert a['split_euler']+a['fixed_euler']==2*a['quotient_euler']
 assert a['ambiguous_edge']['chain_lift_orbits']==2
for row in json.loads((root/'correction_chain_counts.json').read_text()):
 for key,expected in [('chains_Q',row['mu']),('chains_split',row['split_euler']),('chains_fixed',row['fixed_euler'])]:
  assert -1+sum((-1)**i*x for i,x in enumerate(row[key]))==expected
 assert len(row['chains_Q'])==row['rank']-1
 assert all(x>=0 for x in row['excess_chain_orbits'])
 assert sum((-1)**(i+1)*x for i,x in enumerate(row['excess_chain_orbits']))==row['correction']
for row in json.loads((root/'template_counts.json').read_text()):
 assert sum(row['coefficients'])==row['total']
 assert len(row['coefficients'])==sum(row['core'])+1 and row['coefficients'][-1]==1
for row in json.loads((root/'obstruction_replay.json').read_text()):
 assert sum(row['rank_counts'].values())==row['N'] and sum(row['rank_sums'].values())==0
 assert (-1)**row['rank']*row['mu']<0
hashes={}
for p in sorted(root.iterdir()):
 if p.suffix in ['.cpp','.py','.json'] and p.name!='verification200.json':hashes[p.name]=hashlib.sha256(p.read_bytes()).hexdigest()
for name in names:
 p=root/(name+'.columns.tsv')
 if p.exists() and (root/name).exists():
  h=hashlib.sha256()
  with p.open('rb') as f:
   for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
  hashes[p.name]=h.hexdigest()
result=dict(status='PASS',complete_audits=len(rows),all_interval_pairs=sum(a['pairs'] for a in rows if a['mode']=='all'),bottom_endpoints=sum(a['N']-1 for a in rows),results=rows,sha256=hashes)
(root/'verification200.json').write_text(json.dumps(result,indent=2));print(json.dumps({k:v for k,v in result.items() if k not in ['sha256','results']},indent=2))
