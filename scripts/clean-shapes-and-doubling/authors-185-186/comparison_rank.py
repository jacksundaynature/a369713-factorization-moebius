from doubling import *

def rank_image(mu):
    Q=Poset(bottom(mu+(2,)));n=sum(mu)+2;L=n-1;y=len(mu)
    pp=[]
    for perm in it.permutations(range(L)):
        sg=(-1)**sum(perm[i]>perm[j] for i in range(L) for j in range(i+1,L));mask=0;ss=[]
        for e in perm[:-1]:mask|=1<<e;ss.append(mask)
        pp.append((ss,sg))
    prime=1000003;piv={};target=rep(mu)['plus'];cw=0
    for w in words(mu):
        colours=[y]+list(w);vec=[tuple(int(j==c) for j in range(y+1)) for c in colours]
        parts=[]
        for mask in range(1<<L):
            blocks=[];b=vec[0]
            for e in range(L):
                if mask>>e&1:b=add(b,vec[e+1])
                else:blocks.append(b);b=vec[e+1]
            blocks.append(b);parts.append(Q.idx[canon(blocks)])
        col=co.Counter()
        for ss,sg in pp:col[tuple(parts[s] for s in ss)]+=sg
        v={c:a%prime for c,a in col.items() if a%prime}
        while v:
            c=min(v);a=v[c]
            if c not in piv:
                inv=pow(a,-1,prime);piv[c]={r:b*inv%prime for r,b in v.items()};break
            for r,b in piv[c].items():
                val=(v.get(r,0)-a*b)%prime
                if val:v[r]=val
                else:v.pop(r,None)
        cw+=1
        if len(piv)==target:break
    assert len(piv)==target
    return {'mu':mu,'rank_mod_prime':len(piv),'prime':prime,'rational_upper_bound':target,'words_processed':cw}
if __name__=='__main__':
    with open('comparison_rank.jsonl','w') as f:
        for mu in [(a,) for a in range(1,7)]+[(2,1),(2,2),(3,2),(4,2),(2,2,2)]:
            r=rank_image(mu);s=json.dumps(r);print(s,flush=True);f.write(s+'\n');f.flush()
