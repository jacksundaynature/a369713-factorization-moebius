"""Fresh replay of the finite inputs needed for the final field classification."""
import sys,json,time,resource,signal
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-190','../REQ-183','../REQ-187']
from audit import run,beat
from topology import Poset,bottom
from a_homology import filtered
signal.alarm(1100)

def main():
    positives=[]
    for s in [(14,),(8,3),(3,3,3),(4,4),(4,2,2)]:
        a=run(s,pi_test=False)
        assert all(not any(b for d,(b,t) in row['H'].items() if int(d)<row['rank']-2) for row in a['bad'])
        assert all(t>0 and t&(t-1)==0 for t in a['torsion_orders'])
        positives.append({k:a[k] for k in ['shape','nodes','intervals','torsion_orders','seconds','peak_rss_bytes']})
    negatives=[]
    for s in [(15,),(5,4),(5,2,2),(4,3,2),(3,2,2,2)]:
        P=Poset(bottom(s))
        if s==(15,):
            u=tuple((x,) for x in [1,1,1,2,2,2,3,3]);v=((7,),(8,));i=P.idx[u];j=P.idx[v]
        else:i=0;j=P.top
        active=beat(P,P.interval(i,j))
        ans=filtered(dict(up=[x^(1<<k) for k,x in enumerate(P.up)],down=[x^(1<<k) for k,x in enumerate(P.down)],active=active))
        rank=P.rank[j]-P.rank[i];assert any(d<rank-2 and h['rank'] for d,h in ans['homology'].items())
        ans.update(shape=s,lower=P.p[i],upper=P.p[j],rank=rank);negatives.append(ans)
        print('NEGATIVE',s,ans['homology'],flush=True)
    json.dump(dict(positives=positives,negatives=negatives),open('classification_verification.json','w'),indent=2)
if __name__=='__main__':main()
