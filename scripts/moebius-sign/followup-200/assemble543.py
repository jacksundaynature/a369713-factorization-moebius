"""Combine disjoint, fully computed upper-column ranges; compare overlapping bottom values."""
import csv,json,pathlib,itertools
prefix=pathlib.Path('prefix543.tsv')
inputs=[prefix,pathlib.Path('tail1_5_4_3_2_2.json.columns.tsv'),pathlib.Path('tail2_5_4_3_2_2.json.columns.tsv')]
meta=[json.loads(pathlib.Path('tail1_5_4_3_2_2.json').read_text()),json.loads(pathlib.Path('tail2_5_4_3_2_2.json').read_text())]
assert meta[0]['first_column']==1400000 and meta[0]['last_column_exclusive']==1440000
assert meta[1]['first_column']==1440000 and meta[1]['last_column_exclusive']==1455576
streams=[p.open() for p in inputs];readers=[csv.DictReader(f,delimiter='\t') for f in streams]
fields=['id','orbit','ideal','bottom_mu','bad_A','zero_A'];N=pairs=ev=bad=zero=zbottom=overlap=0;prev=-1
with open('as_5_4_3_2_2.json.columns.tsv','w') as out:
 writer=csv.DictWriter(out,fieldnames=fields,delimiter='\t');writer.writeheader()
 for i,raw in enumerate(itertools.zip_longest(*readers)):
  rows=[{k:int(r[k]) for k in fields} if r else None for r in raw]
  available=[r for r in rows if r is not None]
  for r in available[1:]:
   for k in fields[:4]:assert r[k]==available[0][k],(i,k)
   overlap+=1
  source=0 if i<1400000 else 1 if i<1440000 else 2
  r=rows[source];assert r is not None
  if source:assert raw[source]['A_computed']=='1'
  assert r['id']>prev;prev=r['id'];writer.writerow(r)
  w=r['orbit'];N+=w;pairs+=w*r['ideal'];ev+=r['ideal'];bad+=w*r['bad_A'];zero+=w*r['zero_A']
  if r['id'] and not r['bottom_mu']:zbottom+=w
 assert i+1==1455576 and N==2721664
for f in streams:f.close()
assert bad==0
result=dict(shape=[5,4,3,2,2],mode='all',N=N,orbits=1455576,pairs=pairs,evaluated=ev,badA=bad,zeroA=zero,badB=0,zeroB=zbottom,witnessA=None,witnessB=None,overlapping_bottom_comparisons=overlap,
 segments=[dict(first=0,last=1400000,source='prefix543.tsv',run_time_limit_seconds=1100,memory_guard_bytes=3400000000),dict(first=1400000,last=1440000,source=inputs[1].name,seconds=meta[0]['seconds'],rss=meta[0]['rss']),dict(first=1440000,last=1455576,source=inputs[2].name,seconds=meta[1]['seconds'],rss=meta[1]['rss'])])
pathlib.Path('as_5_4_3_2_2.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
