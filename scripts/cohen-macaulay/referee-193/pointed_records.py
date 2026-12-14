from engine_plain import *
signal.alarm(1100)
summary=[]
with open('pointed_records.jsonl','w') as log:
 for shape in [(2,2,1),(3,2,1),(4,1),(3,3,1),(2,2,1,1)]:
  P=Poset(shape); H={}; fixed_count=0; formula_count=0; smaller={}
  def h(i,j):
   core=P.strong_core(P.middle(i,j))
   if core not in H: H[core]=homology(P.faces(core))
   return H[core]
  for j,v in enumerate(P.p):
   B=next(b for b in v if b[-1])
   for i in bits(P.down[j]&~(1<<j)):
    u=P.p[i]; w=next(b for b in u if b[-1]); r=P.rank(i,j)
    lhs=h(i,j); record={'shape':shape,'u':u,'v':v,'rank':r,'lhs_betti':lhs['betti'],'lhs_torsion':lhs['torsion']}
    if w==B:
     fixed_count+=1; rem=tuple(sum(b[k] for b in v)-B[k] for k in range(len(shape)-1))
     if rem not in smaller: smaller[rem]=Poset(rem)
     Q=smaller[rem]; mapped={}
     for z in bits(P.up[i]&P.down[j]):
      blocks=list(P.p[z]); blocks.remove(B); mapped[z]=Q.idx[tuple(sorted(b[:-1] for b in blocks))]
     assert set(mapped.values())==set(bits(Q.up[mapped[i]]&Q.down[mapped[j]]))
     for x in mapped:
      for y in mapped: assert bool((P.up[x]>>y)&1)==bool((Q.up[mapped[x]]>>mapped[y])&1)
     record['case']='fixed'; record['deletion_isomorphism']=True
    elif r==1: record['case']='rank1'
    else:
     formula_count+=1; A=[]
     for z in bits(P.middle(i,j)):
      if P.rank(i,z)==1 and next(b for b in P.p[z] if b[-1])!=w: A.append(z)
     rhs=Counter(); tors=defaultdict(list)
     for a in A:
      ha=h(a,j)
      for k,b in ha['betti'].items():rhs[str(int(k)+1)]+=b
      for k,t in ha['torsion'].items():tors[str(int(k)+1)]+=t
     assert dict(rhs)==lhs['betti'] and dict(tors)==lhs['torsion']
     record.update({'case':'formula10','atoms':[P.p[a] for a in A],'rhs_betti':dict(rhs),'rhs_torsion':dict(tors)})
    log.write(json.dumps(record)+'\n')
  top=h(0,len(P.p)-1)
  summary.append({'shape':shape,'formula_cases':formula_count,'fixed_isomorphisms':fixed_count,'whole_betti':top['betti']})
print(json.dumps(summary,indent=2))
with open('pointed_detailed_summary.json','w') as f:json.dump(summary,f,indent=2)
