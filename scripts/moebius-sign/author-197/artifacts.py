import json,glob,csv
from independent import refinements,leq
D={tuple(d['shape']):d for p in glob.glob('audit_*.json') for d in [json.load(open(p))]}
with open('results.csv','w') as f:
 w=csv.writer(f);w.writerow(['shape','mass','elements','strict_intervals','computed_pairs','A_bad','B_bad','C_bad','A_zero','B_zero','C_zero','seconds','rss_bytes'])
 for s,d in sorted(D.items(),key=lambda x:(sum(x[0]),x[0])):w.writerow([str(s),sum(s),d['N'],d['intervals'],d['computed_pairs']]+[d[p]['bad'] for p in 'ABC']+[d[p]['zero'] for p in 'ABC']+[d['seconds'],d['rss']])
R=json.load(open('verification.json'))
obs={p:[dict(shape=s,**D[tuple(s)][p]) for s in ss] for p,ss in R['minimal_obstructions'].items()}
json.dump(obs,open('obstructions.json','w'),indent=2)
for s in [(5,4,4,2),(20,)]:
 w=D[s]['A']['witnesses'][0];u=tuple(sorted(map(tuple,w['u'])));v=tuple(sorted(map(tuple,w['v'])))
 ps=sorted([p for p in refinements(v) if leq(u,p)],key=lambda p:(-len(p),p));idx={p:i for i,p in enumerate(ps)}
 down=[sorted(idx[q] for q in refinements(p) if q in idx and q!=p) for p in ps];mu=[1]
 for j in range(1,len(ps)):mu.append(-sum(mu[i] for i in down[j]))
 assert mu[-1]==w['mu']
 json.dump(dict(shape=s,vertices=ps,strict_down=down,mu_from_lower=mu),open('certificate_'+'_'.join(map(str,s))+'.json','w'),indent=2)
print('PASS: CSV, obstruction list, and two full interval certificates')
