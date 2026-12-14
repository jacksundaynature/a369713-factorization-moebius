"""Exact all-interval audit with beat reductions and integral chain complexes.

The poset and integer engines are explicitly reused from REQ-183/187.
Every strict interval is visited. No inference from global cleanness is used.
"""
import sys, json, time, signal, resource, itertools
sys.dont_write_bytecode=True
sys.path[:0]=['../REQ-183','../REQ-187']
from topology import Poset,bottom,bits,simplicial_homology,H_CACHE
from a_homology import filtered
from a_posets import fundamental,face_counts
from collections import Counter

signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(TimeoutError('840 second guard')))
signal.alarm(840)

def beat(P,mask):
    while mask:
        old=mask
        for v in list(bits(mask)):
            lo=P.down[v]&mask&~(1<<v); hi=P.up[v]&mask&~(1<<v)
            if lo:
                k=lo.bit_length()-1
                if not lo&~P.down[k]: mask^=1<<v; continue
            if hi:
                k=(hi&-hi).bit_length()-1
                if not hi&~P.up[k]: mask^=1<<v
        if mask==old: return mask
    return mask

def run(shape,symmetry=False,inherited=None,pi_test=True):
    start=time.monotonic();P=Poset(bottom(shape));up=[m&~(1<<i) for i,m in enumerate(P.up)];down=[m&~(1<<i) for i,m in enumerate(P.down)]
    print('START',shape,P.N,flush=True)
    cache={};stats=Counter();hist=Counter();bad=[]; pi_fail=[]; torsions=set()
    perms=[g for g in itertools.permutations(range(len(shape))) if all(shape[j]==shape[g[j]] for j in range(len(shape)))] if symmetry else [tuple(range(len(shape)))]
    def act(p,g):return tuple(sorted(tuple(b[k] for k in g) for b in p))
    representatives=0
    for i in range(P.N):
        if i%100==0: print('PROGRESS',shape,i,dict(stats),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
        images=[P.idx[act(P.p[i],g)] for g in perms]
        if i!=min(images):continue
        lo_weight=len(set(images));stab=[g for g,k in zip(perms,images) if k==i]
        for j in bits(up[i]):
            orbit={P.idx[act(P.p[j],g)] for g in stab}
            if j!=min(orbit):continue
            weight=lo_weight*len(orbit);representatives+=1
            rank=P.rank[j]-P.rank[i];hist[rank]+=weight;mask=P.interval(i,j)
            if rank==1: H={-1:(1,())}; pi=True;stats['rank1']+=1
            elif rank==2:
                b=bin(mask).count('1')-1;H={0:(b,())} if b else {};pi=True;stats['rank2']+=1
            elif inherited is not None and i==0 and j==P.top:
                H=inherited;pi=False;stats['inherited_full_homology']+=1
                if any(d<rank-2 for d in H):bad.append(dict(lower=P.p[i],upper=P.p[j],rank=rank,H=H,multiplicity=weight))
            else:
                active=beat(P,mask)
                if bin(active).count('1')==1: H={};pi=True;stats['beat_contractible']+=1
                elif active in cache: H,pi=cache[active];stats['mask_cache']+=1
                else:
                    counts=face_counts(up,active)
                    if sum(counts)<6000:
                        H=simplicial_homology(P,active);stats['direct']+=1
                    else:
                        ans=filtered(dict(up=up,down=down,active=active))
                        H={int(d):(g['rank'],tuple(g['torsion'])) for d,g in ans['homology'].items()};stats['filtered']+=1
                    if pi_test and rank>=4 and not any(d<rank-2 for d in H):
                        f=fundamental(up,active);pi=f['components']==1 and f['remaining']==0
                        stats['pi1_certificates']+=1
                    else: pi=rank<4
                    cache[active]=(H,pi)
                    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>3_500_000_000: raise MemoryError('3.5 GB guard')
                if any(d<rank-2 for d in H):
                    bad.append(dict(lower=P.p[i],upper=P.p[j],rank=rank,H=H,multiplicity=weight))
                elif pi_test and not pi: pi_fail.append([i,j,rank])
            for d,(b,ts) in H.items():torsions.update(ts)
            # Mobius checks on nontrivial reduced complexes, computed independently.
            if rank>=3 and H:
                euler=sum((-1 if d%2 else 1)*b for d,(b,t) in H.items())
                assert euler==P.mobius(i,j),(shape,i,j,H)
    total_pairs=sum(bin(m).count('1') for m in up);assert sum(hist.values())==total_pairs
    result=dict(shape=shape,nodes=P.N,intervals=sum(hist.values()),interval_representatives=representatives,symmetry_order=len(perms),ranks=dict(hist),bad=bad,pi1_unresolved=pi_fail,pi1_checked=pi_test,methods=dict(stats),torsion_orders=sorted(torsions),seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    key='_'.join(map(str,shape));json.dump(result,open('audit_'+key+'.json','w'))
    print(json.dumps({k:v for k,v in result.items() if k not in ['bad','pi1_unresolved']})+' bad='+str(len(bad))+' pi_unresolved='+str(len(pi_fail)),flush=True)
    H_CACHE.clear()
    return result

if __name__=='__main__':
    for s in sys.argv[1:]:run(tuple(map(int,s.split(','))))
