"""Replay all nine distinct obstruction witnesses needed for A and B."""
from split_correction import partitions,refs,le,bottom
from collections import Counter
import json,pathlib,time
rows=json.loads(pathlib.Path('split_corrections.json').read_text())
cases=[('5_5',bottom((5,5)),((2,2),(3,3)),-2),('3_3_3_3',bottom((3,3,3,3)),((1,1,1,1),)*3,2),('6_3_3',bottom((6,3,3)),((1,1,1),(2,1,1),(3,1,1)),3),('7_3_2',bottom((7,3,2)),((2,1,0),(2,1,1),(3,1,1)),12),('20',((1,),)*5+((3,),)*5,((8,),(12,)),-2),('13_4',bottom((13,4)),((6,2),(7,2)),10)]
for name,u,v,expected in cases:
 start=time.monotonic();u=tuple(sorted(u));v=tuple(sorted(v));ps=sorted((p for p in refs(v) if le(u,p)),key=lambda p:(-len(p),p));mu={};rc=Counter();rs=Counter()
 for p in ps:
  val=1 if p==u else -sum(mu.get(q,0) for q in refs(p) if q!=p);mu[p]=val;r=len(u)-len(p);rc[r]+=1;rs[r]+=val
 assert mu[v]==expected
 row=dict(name=name,u=u,v=v,rank=len(u)-len(v),N=len(ps),mu=mu[v],rank_counts=dict(rc),rank_sums=dict(rs),seconds=time.monotonic()-start);rows.append(row);print(name,len(ps),mu[v],row['seconds'],flush=True);refs.cache_clear();partitions.cache_clear();le.cache_clear()
pathlib.Path('obstruction_replay.json').write_text(json.dumps(rows,indent=2))
