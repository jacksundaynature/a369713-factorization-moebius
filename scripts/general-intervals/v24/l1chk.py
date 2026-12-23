"""Lemma L1 on the complete lists: realizations beside t with xe as a member / inside a larger member; size of the orbit of the mark
(orbits recomputed by obsS.py agree with the field orb). Also the outer pairs cx, ce of atoms in the orbit."""
import pickle
from collections import Counter
for rk in (5,6):
    n=Counter();ex=[]
    for r in pickle.load(open(f'out/side{rk}.pkl','rb')):
        c,x,e=r['t'];xe=tuple(sorted((x,e)));S=[R for R,_ in r['side']]
        lit=any(xe in [tuple(sorted(g)) for g in R] for R in S);inn=any(x in g and e in g and len(g)>2 for R in S for g in R)
        n['t']+=1;n['literal',lit,'larger',inn,'orbit=1',r['orb']==1]+=1
        orb={xe}|{tuple(sorted(map(int,s.split(',')))) for s in r['orba'].split(';') if s!='-'}
        for o in orb: n['orbit atom packs beside t',o==xe,any(all(Counter(g)[v]>=k for v,k in Counter(o).items()) for R in S for g in R),'orbit=1',len(orb)==1]+=1
    print(rk);[print('  ',k,v) for k,v in sorted(n.items(),key=str)]
