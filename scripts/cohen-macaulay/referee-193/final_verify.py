import json, hashlib, os
expected=[('positive14.json',135,5173),('positive73.json',257,8805),('positive333.json',686,27218)]
for fn,n,c in expected:
 d=json.load(open(fn)); assert (d['elements'],d['strict_intervals'])==(n,c)
 assert sum(d['rank_counts'].values())==c and not d['bad'] and not d['pi_bad']
 print(fn,'PASS',c,'intervals','dimension>=2',sum(v for k,v in d['rank_counts'].items() if int(k)>=4),'rss',d['peak_rss'])
w=json.load(open('raw_witnesses.json'))
for d in w:
 assert d['mu']==-1+sum((-1)**i*f for i,f in enumerate(d['f']))
 print('WITNESS',d['shape'],d['betti'],d['torsion'],'mu',d['mu'])
p=json.load(open('pointed.json')); print('POINTED',sum(d['strict'] for d in p),'intervals;',sum(d['formula'] for d in p),'formula cases;',sum(d['fixed'] for d in p),'fixed')
r=json.load(open('rational44.json'))
assert r['strict_intervals']==1808 and len(r['bad'])==2
assert all(not any(int(k)!=b['rank']-2 for k in b['betti']) for b in r['bad'])
assert all(x==2 for b in r['bad'] for tors in b['torsion'].values() for x in tors)
print('RATIONAL (4,4): PASS; exactly 2 integral bad intervals, exclusively 2-torsion')
a=json.load(open('additional.json'))
assert a[1]['betti']=={'0':1,'1':2}
assert a[2]['betti']=={'5':1,'6':14} and a[3]['betti']=={'5':1,'6':143}
print('ADDITIONAL: PASS')
c=json.load(open('connectivity_replay.json'))
assert sum(x['certified_intervals'] for x in c)==12321
print('CONNECTIVITY CERTIFICATE REPLAY: PASS; 12321 intervals')
hashes={}
for fn in sorted(os.listdir('.')):
 if fn != 'artifact_hashes.json' and fn.endswith(('.py','.json','.gz')):
  h=hashlib.sha256()
  with open(fn,'rb') as f:
   for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk)
  hashes[fn]=h.hexdigest()
with open('artifact_hashes.json','w') as f: json.dump(hashes,f,indent=2)
print('FINAL: PASS')
