import sys,json,time,resource,signal
sys.dont_write_bytecode=True
sys.path.insert(0,'research/codex/REQ-183')
from topology import Poset
signal.alarm(1100)
start=time.monotonic();records=[]
for n in range(22,46):
 if n<=30:
  d=json.load(open(f'audit_{n}.json'));w=d['C']['witnesses'][0];u=w['u'];value=w['mu']
 else:
  w=json.load(open('scalar_witnesses.json'))[str(n)];u=[[x] for x in w['u']];value=w['mu']
 P=Poset(tuple(sorted(map(tuple,u))));mu=P.mobius(0,P.N-1)
 assert mu==value and mu*(-1)**(len(u)-1)<0
 rec={'n':n,'u':[b[0] for b in u],'mu':mu,'rank':len(u)-1,'N':P.N};records.append(rec)
 print(rec,flush=True)
 with open('scalar_replay.json','w') as f:json.dump(dict(records=records,seconds=time.monotonic()-start,rss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),f,indent=2)
