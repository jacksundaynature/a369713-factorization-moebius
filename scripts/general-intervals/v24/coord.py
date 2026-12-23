"""ANS-335 (2): beta E(d,z0) = E'(beta_D d, beta_0 z0), all unprotected t, all pairs of types, all beta (rank 5; rank 6 with a time limit).  usage coord.py rank seconds"""
from bl import *
rk,lim=sys.argv[1],float(sys.argv[2]);D='./';I_=lambda s:T(int(v) for v in s.split(','))
cl=defaultdict(dict)
for q in csv.DictReader(open(D+f'delta{rk}.tsv'),delimiter='\t'):
    if q['prot_a']=='0' and q['prot_b']=='0': cl[q['hI']].setdefault((I_(q['W']),I_(q['y'])),[]).append((int(q['c']),int(q['x']),int(q['e'])))
def prep(W,y,ts):
    p=P(W,y);o={}
    for c,x,e in ts:
        t=[t for t in p.delta if p.normal(t)==(c,)+T((x,e))][0];W0=Counter(W)-Counter((c,c,c,x,e))
        up=[u for u in p.rk if t in p.dn[u]]
        o[t]={(d,u):T(list((Counter(d)-W0).elements())+list((Counter(u)-Counter((2*c,3*c))).elements())) for d in p.dn[t] for u in up}
        assert all(z in p.rk for z in o[t].values())
    return p,o
H=sorted(cl);random.seed(9);random.shuffle(H);n=Counter();T0=time.time()
for h in H:
    if time.time()-T0>lim: break
    L=[prep(W,y,ts) for (W,y),ts in sorted(cl[h].items())];n['buckets']+=1
    for i in range(len(L)):
        for j in range(i,len(L)):
            A,E=L[i];B,E2=L[j]
            for f in isos(A,B):
                n['beta']+=1
                for t in E:
                    n['t']+=1;e2=E2[f[t]]
                    for (d,u),z in E[t].items():
                        n['cases']+=1;n['FAIL']+=f[z]!=e2[f[d],f[u]]
print('rank',rk,'of',len(H),dict(n),'%.0fs'%(time.time()-T0))
