"""Combine disjoint, fully computed upper-column ranges; compare overlapping bottom values."""
import csv,json,pathlib,itertools
prefix=pathlib.Path('prefix7.tsv')
inputs=[prefix,pathlib.Path('tail_7_2_2_2_2_2.json.columns.tsv')]
meta=json.loads(pathlib.Path('tail_7_2_2_2_2_2.json').read_text())
assert meta['first_column']==185900 and meta['last_column_exclusive']==186125
streams=[p.open() for p in inputs];readers=[csv.DictReader(f,delimiter='\t') for f in streams]
fields=['id','orbit','ideal','bottom_mu','bad_A','zero_A'];N=pairs=ev=bad=zero=zbottom=overlap=0;prev=-1
with open('as_7_2_2_2_2_2.json.columns.tsv','w') as out:
 writer=csv.DictWriter(out,fieldnames=fields,delimiter='\t');writer.writeheader()
 for i,raw in enumerate(itertools.zip_longest(*readers)):
  rows=[{k:int(r[k]) for k in fields} if r else None for r in raw]
  available=[r for r in rows if r is not None]
  for r in available[1:]:
   for k in fields[:4]:assert r[k]==available[0][k],(i,k)
   overlap+=1
  source=0 if i<185900 else 1
  r=rows[source];assert r is not None
  if source:assert raw[source]['A_computed']=='1'
  assert r['id']>prev;prev=r['id'];writer.writerow(r)
  w=r['orbit'];N+=w;pairs+=w*r['ideal'];ev+=r['ideal'];bad+=w*r['bad_A'];zero+=w*r['zero_A']
  if r['id'] and not r['bottom_mu']:zbottom+=w
 assert i+1==186125 and N==12466025
for f in streams:f.close()
assert bad==0
result=dict(shape=[7,2,2,2,2,2],mode='all',N=N,orbits=186125,pairs=pairs,evaluated=ev,badA=bad,zeroA=zero,badB=0,zeroB=zbottom,witnessA=None,witnessB=None,overlapping_bottom_comparisons=overlap,
 segments=[dict(first=0,last=185900,source='prefix7.tsv',run_time_limit_seconds=1100,memory_guard_bytes=3400000000),dict(first=185900,last=186125,source=inputs[1].name,seconds=meta['seconds'],rss=meta['rss'])])
pathlib.Path('as_7_2_2_2_2_2.json').write_text(json.dumps(result,indent=2));print(json.dumps(result,indent=2))
