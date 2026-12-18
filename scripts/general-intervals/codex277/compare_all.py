"""Cross-campaign comparison; exact tests for every surviving invariant mismatch."""
import json,time,resource,signal
from collections import Counter,defaultdict
from engine import Pair,isomorphism,Limit
from classify import freeze
FILES=['mutations-277-200.json','pilot-recovered.json','mutations-278-4000.json','c3-family-279-6000.json','cap-audit.json','structured.json','c3-enriched.json']

def main():
 start=time.monotonic();records={};ct=Counter();groups=defaultdict(list);tests=[];hits=[]
 for filename in FILES:
  data=json.load(open(filename))
  for rec in data['records']:
   key=(tuple(rec['w']),tuple(rec['y']))
   rr=dict(rec,source=filename)
   if key not in records or 'profile' in rec:records[key]=rr
 for (w,y),rec in records.items():
  rank=len(w)-len(y)
  if 'profile' in rec:cheap=(rank,)+tuple(rec['profile'][:3])
  else:cheap=tuple(rec['cheap'])
  groups[cheap].append(rec)
 ct['unique_intervals']=len(records)
 for key,rs in groups.items():
  for i,a in enumerate(rs):
   for b in rs[:i]:
    both='profile' in a and 'profile' in b
    if both:
     inva=(a['rho'],a['D'],freeze(a['fibers']));invb=(b['rho'],b['D'],freeze(b['fibers']))
     if inva==invb:continue
     if a['profile']!=b['profile']:
      ct['rejected_by_full_rank_profile']+=1;continue
     ct['equal_full_profile_different_invariant_pairs']+=1
    elif a['rho']==b['rho']:continue
    else:
     # A previously capped interval has more than 8000 elements;
     # no fully constructed interval of that campaign has that many.
     if a['source']=='cap-audit.json' and 'profile' in b and sum(b['profile'])<=8000:continue
     if b['source']=='cap-audit.json' and 'profile' in a and sum(a['profile'])<=8000:continue
     ct['partial_profile_different_rho_pairs']+=1
    try:
     p=Pair(a['w'],a['y']);q=Pair(b['w'],b['y'])
     pp=p.poset(250000);qq=q.poset(250000)
     mp=isomorphism(pp,qq)
     ct['actual_isomorphism_tests']+=1
     ct['tests_with_different_rho']+=a['rho']!=b['rho']
     ct['tests_same_rho_other_invariant']+=a['rho']==b['rho']
     tests.append(dict(a=[a['source'],a['name']],b=[b['source'],b['name']],rho=[a['rho'],b['rho']],sizes=[len(pp.nodes),len(qq.nodes)],isomorphic=mp is not None))
     if mp is not None:ct['hits']+=1;hits.append(dict(a=a,b=b,mapping=mp))
    except Limit as ex:ct['unresolved_pairs']+=1;tests.append(dict(a=a,b=b,error=str(ex)))
 out=dict(counts=dict(ct),tests=tests,hits=hits,elapsed_seconds=round(time.monotonic()-start,3),maxrss=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
 json.dump(out,open('combined-comparison.json','w'));print(json.dumps({k:v for k,v in out.items() if k not in ('tests','hits')}))
if __name__=='__main__':
 signal.signal(signal.SIGALRM,lambda *_: (_ for _ in ()).throw(TimeoutError('19 minute wall limit')));signal.alarm(1140)
 main()
