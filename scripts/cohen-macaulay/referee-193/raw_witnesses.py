import json, time, signal, resource
import engine_plain as E
signal.alarm(1100)
ans=[]
for w in json.load(open('witnesses.json')):
 start=time.monotonic(); P=E.Poset(tuple(w['shape']))
 u=tuple(tuple(x) for x in w['u']); v=tuple(tuple(x) for x in w['v'])
 h=E.analyze(P,P.idx[u],P.idx[v],raw=True); h['shape']=w['shape']; h['seconds']=time.monotonic()-start
 assert h['betti']==w['betti'] and h['torsion']==w['torsion']
 ans.append(h); print('RAW',h,flush=True)
 with open('raw_witnesses.json','w') as f: json.dump(ans,f,indent=2)
print('PEAK_RSS',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
