"""Print final numeric summaries directly from retained computation artifacts."""
import json
from collections import Counter
names=['mutations-277-200','mutations-278-4000','c3-family-279-6000','structured','c3-enriched']
for name in names:
 d=json.load(open(name+'.json'));rs=d['records'];c=d['counts']
 if name=='mutations-278-4000':rs=rs+json.load(open('cap-audit.json'))['records']
 print(json.dumps(dict(campaign=name,counts=c,recorded_intervals=len(rs),blocks_range=[min(len(r['w']) for r in rs),max(len(r['w']) for r in rs)],rank_range=[min(len(r['w'])-len(r['y']) for r in rs),max(len(r['w'])-len(r['y']) for r in rs)],rho_range=[min(r['rho'] for r in rs),max(r['rho'] for r in rs)],hits=len(d['hits']),elapsed_seconds=d['elapsed_seconds'],maxrss_bytes=d['maxrss'])))
d=json.load(open('combined-comparison.json'))
print('COMBINED',json.dumps(dict(counts=d['counts'],hits=len(d['hits']),unresolved_pairs=d['counts'].get('unresolved_pairs',0),elapsed_seconds=d['elapsed_seconds'],maxrss_bytes=d['maxrss'])))
print('CENSUS',json.dumps(json.load(open('rank3-census.json'))['table']))
