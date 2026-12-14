import json,glob,hashlib,math
from pathlib import Path

def shapes(n,hi=None,lo=2):
 if not n:yield ();return
 for a in range(min(n,hi or n),lo-1,-1):
  for t in shapes(n-a,a,lo):yield (a,)+t
D={tuple(d['shape']):d for p in glob.glob('audit_*.json') for d in [json.load(open(p))]}
def contains(s,t):return len(s)>=len(t) and all(a>=b for a,b in zip(s,t))
for n in range(2,14):
 for s in shapes(n):assert s in D,(n,s)
for n in range(2,31):assert (n,) in D
for n in range(4,21):
 for b in range(2,n//2+1):assert (n-b,b) in D
for d in D.values():
 assert not d['top_only'] and d['coverage']==d['intervals']
 assert d['rss']<4_000_000_000 and d['seconds']<1200
for p in 'AB':
 for s,d in D.items():
  if d[p]['bad']:assert all(e[p]['bad'] for t,e in D.items() if contains(t,s))
cores={s:d for s,d in D.items() if min(s)>=2}
mins={}
for p in 'ABC':
 B=[s for s,d in cores.items() if d[p]['bad']]
 mins[p]=sorted([s for s in B if not any(t!=s and contains(s,t) for t in B)],key=lambda s:(sum(s),s))
 # For C, check every proper core predecessor rather than assuming heredity.
 for s in mins[p]:
  for n in range(2,sum(s)):
   for t in shapes(n):
    if contains(s,t):assert t in D and not D[t][p]['bad'],(p,s,t)
# Exact strip statements and strict versions within their complete positive domains.
for a in range(2,14):
 for b in range(2,min(7,a)+1):
  good=(b<=4 or b==5 and a<=11 or b==6 and a==6)
  assert (D[(a,b)]['C']['bad']==0)==good
  if good:assert (D[(a,b)]['C']['zero']==0)==(math.gcd(a,b)<=2)
for b,threshold in [(2,14),(3,14),(4,14),(5,12),(6,7),(7,7)]:
 if b==4:continue # Scale the second coordinate of b=2 witnesses.
 for a in range(threshold,threshold+b):assert D[(a,b)]['C']['bad']>0,(a,b)
for n in range(2,22):assert not D[(n,)]['C']['bad']
for n in range(2,20):assert not D[(n,)]['A']['bad']
R=json.load(open('scalar_replay.json'))
assert [r['n'] for r in R['records']]==list(range(22,46))
for r in R['records']:assert sum(r['u'])==r['n'] and r['mu']*(-1)**r['rank']<0
assert D[(11,4)]['A']['bad']==0 and D[(12,4)]['B']['bad']==0
ind=json.load(open('independent_full.json'))
assert len(ind['records'])==10
assert len(json.load(open('independent_witnesses.json'))['records'])==15
stats=[]
for n in range(2,16):
 ds=[d for s,d in cores.items() if sum(s)==n]
 stats.append(dict(n=n,shapes=len(ds),N=sum(d['N'] for d in ds),intervals=sum(d['intervals'] for d in ds),computed_pairs=sum(d['computed_pairs'] for d in ds),bad_shapes={p:sum(d[p]['bad']>0 for d in ds) for p in 'ABC'}))
hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in Path('.').glob('*') if p.is_file() and p.suffix in ['.py','.cpp','.json'] and p.name!='verification.json'}
result=dict(status='PASS',minimal_obstructions=mins,per_mass=stats,core_shapes=len(cores),core_intervals=sum(d['intervals'] for d in cores.values()),core_computed_pairs=sum(d['computed_pairs'] for d in cores.values()),max_audit_seconds=max(d['seconds'] for d in D.values()),max_audit_rss=max(d['rss'] for d in D.values()),hashes=hashes)
Path('verification.json').write_text(json.dumps(result,indent=2))
print(json.dumps({k:v for k,v in result.items() if k not in ['hashes','per_mass']},indent=2))
