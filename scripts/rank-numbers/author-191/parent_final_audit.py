"""Independent final audit of finite rank claims and overlap checks."""
import json,csv,collections,hashlib
from pathlib import Path
R=Path(__file__).resolve().parent
ref={};ref_counts=collections.Counter()
for f in ['posets_results.jsonl','posets_n10.jsonl','posets_two_color_11_17.jsonl']:
 for line in open(R/f):
  r=json.loads(line);ref[tuple(r['shape'])]=('poset',r['W_k'])
  assert r['sperner'] and all(q['saturates_smaller'] for q in r['adjacent'])
for line in open(R/'parent_twocolor_rows.jsonl'):
 r=json.loads(line);s=(r['a'],r['b'])
 if s in ref:assert ref[s][1]==r['W']
 else:ref[s]=('two_color',r['W'])
for line in open(R/'parent_marked_rows.jsonl'):
 r=json.loads(line);s=(r['a'],)+(1,)*r['j']
 if s in ref:assert ref[s][1]==r['W']
 else:ref[s]=('marked',r['W'])
counts=collections.Counter();by_n=collections.Counter()
for line in open(R/'ranks_all40.jsonl'):
 r=json.loads(line);s=tuple(r['shape']);n=sum(s);w=list(map(int,r['ranks']))
 assert len(w)==n and w[0]==w[-1]==1
 bad=[k for k in range(2,n) if w[k-1]**2<w[k-2]*w[k]]
 expected=(len(s)==1 and n>=4) or (len(s)==2 and min(s)>=4)
 assert bool(bad)==expected,(s,bad)
 if len(s)==2 and bad:assert bad==[n-1]
 down=False
 for x,y in zip(w,w[1:]):
  if x>y:down=True
  elif x<y:assert not down,s
 if s in ref:assert ref[s][1]==w,s;ref_counts[ref[s][0]]+=1
 counts['shapes']+=1;counts['lc_shapes']+=bool(bad);counts['lc_positions']+=len(bad)
 by_n[n]+=1
assert counts=={'shapes':215307,'lc_shapes':326,'lc_positions':501},counts
# Exact full-list description of ordinary-partition LC failures in the tested range.
threshold={1:4,3:8,5:11,7:15,9:19,11:20,13:24,15:31,17:32,19:36,21:43,23:44,25:51}
special={(13,7),(29,15),(41,21),(49,25)}
actual={(int(q['shape']),int(q['shape'])-int(q['k'])) for q in csv.DictReader(open(R/'parent_lc_failures.csv')) if ',' not in q['shape']}
expected={(n,r) for r,m in threshold.items() for n in range(m,2001)}|special
assert actual==expected
# Two-colour scan: every failure is exactly the predicted last interior index.
actual_two={(int(q['a']),int(q['b']),int(q['k'])) for q in csv.DictReader(open(R/'parent_twocolor_failures.csv'))}
expected_two={(a,b,a+b-1) for b in range(4,17) for a in range(b,401)}
assert actual_two==expected_two
out={'all40':dict(counts),'overlap_checks':dict(ref_counts),'ordinary_failure_positions':len(actual),'two_colour_failure_positions':len(actual_two),'all_checks_passed':True}
(R/'parent_final_audit.json').write_text(json.dumps(out,indent=2));print(json.dumps(out,indent=2))
