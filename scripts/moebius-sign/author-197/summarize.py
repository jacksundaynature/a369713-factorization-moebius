import json,glob
D=[json.load(open(p)) for p in glob.glob('audit_*.json')]
D.sort(key=lambda d:(sum(d['shape']),d['shape']))
def contains(s,t):return len(s)>=len(t) and all(a>=b for a,b in zip(s,t))
for prop in 'ABC':
 bad=[d for d in D if d[prop]['bad']]
 mins=[d for d in bad if not any(e is not d and contains(d['shape'],e['shape']) for e in bad)]
 print(prop,'minimal',[(d['shape'],d[prop]['bad']) for d in mins])
 for d in mins:print(d['shape'],d[prop]['witnesses'][0])
 print('one',[(d['shape'][0],d[prop]['bad']) for d in D if len(d['shape'])==1])
print('core totals',len([d for d in D if sum(d['shape'])<=12]),sum(d['intervals'] for d in D if sum(d['shape'])<=12))
print('strictC good', [d['shape'] for d in D if not d['C']['bad'] and not d['C']['zero']])
