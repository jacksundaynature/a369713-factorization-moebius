import json
from engine import Pair,isomorphism
x=json.load(open('c3-enriched.json'));valid={r['name'] for r in x['records']}
candidates=[r for r in x['c3examples'] if r['rho']==3 and r['new_rho']==6 and r['name']+'-split' in valid]
r=min(candidates,key=lambda r:(max(r['w']),r['w'],r['y']))
p=Pair(r['w'],r['y']);q=p.replace(tuple(r['g']))
a=p.poset(250000);b=q.poset(250000)
out=dict(name=r['name'],w=p.w,y=p.y,g=r['g'],new_w=q.w,new_y=q.y,conditions=p.conditions(tuple(r['g'])),sumfree=[p.sumfree,q.sumfree],rho=[len(p.realizations),len(q.realizations)],realizations=p.realizations,new_realizations=q.realizations,profiles=[a.profile,b.profile],sizes=[len(a.nodes),len(b.nodes)],isomorphic=isomorphism(a,b) is not None)
json.dump(out,open('chosen-example.json','w'));print(json.dumps(out))
