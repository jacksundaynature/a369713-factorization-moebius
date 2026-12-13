from detachment import *
with open('refined_detachment.jsonl','w') as f:
 for mu in [(a,) for a in range(2,7)]+[(2,1),(2,2),(3,2),(4,2),(2,2,2)]:
    P=Poset(bottom(mu+(2,)));W=P.p[0];ex=[i for i in bits(P.proper) if det(P.p[i])==W]
    A=[i for i in ex if len(W)-len(P.p[i])==1]
    a0=next(i for i in A if any(b[-1]==2 for b in P.p[i]));aa=[i for i in A if i!=a0]
    cs=[i for i in ex if len(W)-len(P.p[i])==2 and all(b[-1]<2 for b in P.p[i])]
    K=P.proper&~sum(1<<i for i in aa)
    hh=homology(P,K);ls=[homology(P,P.up[i]&P.proper&~(1<<i))['H'] for i in cs]
    assert hh['H']==shift_sum(ls)
    r=dict(mu=mu,B=hh['H'],split_links=ls);s=json.dumps(r);print(s,flush=True);f.write(s+'\n');f.flush()
