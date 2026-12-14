from engine import *
signal.alarm(1100)
specs=[((4,4),None,((2,2),(2,2))),((4,2,2),None,((2,1,1),(2,1,1))),((2,2,2,2),None,((1,1,1,1),(1,1,1,1))),((8,2),((1,0),)*4+((2,0),)*2+((0,1),)*2,((4,1),(4,1))),((15,),tuple((x,) for x in [1,1,1,2,2,2,3,3]),((7,),(8,)))]
results=[]
for shape,u,v in specs:
 start=time.monotonic(); P=Poset(shape); i=0 if u is None else P.idx[tuple(sorted(u))]; j=P.idx[tuple(sorted(v))]
 h=analyze(P,i,j); h['shape']=shape; h['u']=P.p[i]; h['v']=P.p[j]
 h['elements_by_rank']={str(r):[P.p[z] for z in bits(P.up[i]&P.down[j]) if P.rank(i,z)==r] for r in range(P.rank(i,j)+1)}
 h['raw_f']=list(map(len,P.faces(P.middle(i,j))))
 results.append(h)
 print('WITNESS',shape,{k:v for k,v in h.items() if k not in ['elements_by_rank']},'seconds',time.monotonic()-start,flush=True)
 with open('witnesses.json','w') as f: json.dump(results,f,indent=2)
