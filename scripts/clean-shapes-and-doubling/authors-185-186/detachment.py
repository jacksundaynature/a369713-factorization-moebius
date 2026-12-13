from doubling import *

def shift_sum(results):
    out={}
    for H in results:
        for d,(f,t) in H.items():
            old=out.setdefault(d+1,[0,[]]);old[0]+=f;old[1]+=t
    return {d:(v[0],sorted(v[1])) for d,v in out.items() if v[0] or v[1]}
def det(p):
    x=tuple([0]*(len(p[0])-1)+[1]);out=[x,x]
    for b in p:
        r=b[:-1]+(0,)
        if any(r):out.append(r)
    return canon(out)
def run_det(mu):
    P=Poset(bottom(mu+(2,)));W=P.p[0]
    dd=[P.idx[det(p)] for p in P.p]
    for i in range(P.N):
        assert P.down[i]>>dd[i]&1 and dd[dd[i]]==dd[i]
        for j in bits(P.up[i]):assert P.up[dd[i]]>>dd[j]&1
    ex=[i for i in bits(P.proper) if dd[i]==0]
    A=[i for i in ex if len(W)-len(P.p[i])==1];E=[i for i in ex if len(W)-len(P.p[i])==2]
    assert set(A+E)==set(ex)
    D=P.proper&~sum(1<<i for i in ex);D1=P.proper&~sum(1<<i for i in A)
    dcore,_=beat(P,D);assert bin(dcore).count('1')==1
    res={'mu':mu,'A':[],'E':[]}
    for name,inds in [('A',A),('E',E)]:
        for i in inds:
            mask=P.up[i]&P.proper&~(1<<i); h=homology(P,mask)
            res[name].append(dict(partition=P.p[i],H=h['H']))
    direct=homology(P,D1);pred=shift_sum([r['H'] for r in res['E']]);assert direct['H']==pred
    res['D1']=direct;return res
if __name__=='__main__':
    with open('detachment.jsonl','w') as f:
        for mu in [(a,) for a in range(2,7)]+[(2,1),(2,2),(3,2),(4,2),(2,2,2)]:
            r=run_det(mu);s=json.dumps(r);print(s,flush=True);f.write(s+'\n');f.flush()
