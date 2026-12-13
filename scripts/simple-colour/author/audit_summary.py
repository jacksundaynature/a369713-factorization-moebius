"""Aggregate completed REQ-183 artifacts; does not create the answer document."""
import json, hashlib
from pathlib import Path
from collections import Counter
out={}
for fn in ['intervals_n8.jsonl','intervals_441.jsonl','intervals_22221.jsonl','matching_n8.jsonl','matching_441.jsonl']:
 p=Path(fn)
 if not p.exists():continue
 data=[json.loads(x) for x in p.read_text().splitlines() if x.strip()]
 out[fn]={'rows':len(data),'intervals':sum(x.get('intervals',0) for x in data),'bad_intervals':sum(len(x.get('bad',[])) for x in data),'faces_checked':sum(x.get('matching',{}).get('faces_including_empty',0) for x in data),'seconds':sum(x.get('seconds',0) for x in data)}
 for x in data:
  if x.get('bad'):
   out[fn]['bad_records']=x['bad']
out['sha256']={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in map(Path,['topology.py','validate.py'])}
Path('verification_summary.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
