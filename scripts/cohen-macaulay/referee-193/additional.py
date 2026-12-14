from engine import *
signal.alarm(1100)
res=[]
for shape in [(15,),(9,2),(5,4),(4,3,2)]:
 start=time.monotonic(); P=Poset(shape)
 if shape==(15,):
  u=tuple((x,) for x in [1,1,1,2,2,2,3,3]); v=((7,),(8,)); raw=True
 elif shape==(9,2):
  u=tuple(sorted([(1,0),(2,0),(2,0),(3,0),(0,1),(1,1)])); v=tuple(sorted([(4,0),(2,1),(3,1)])); raw=True
 else: u=P.p[0]; v=P.p[-1]; raw=False
 i=P.idx[u]; j=P.idx[v]; h=analyze(P,i,j,raw=raw); h['shape']=shape; h['seconds']=time.monotonic()-start
 if shape==(9,2): h['elements_by_rank']={str(r):[P.p[z] for z in bits(P.up[i]&P.down[j]) if P.rank(i,z)==r] for r in range(4)}
 res.append(h)
 print('EXTRA',shape,h,flush=True)
 with open('additional.json','w') as f: json.dump(res,f,indent=2)
