"""Replay positive maxima with independent packing and the REQ-185 chain engine."""
import sys,time,json,resource
sys.dont_write_bytecode=True
sys.path.insert(0,'../REQ-')
from homology185 import filtered_complex,Chain
from independent import vector_partitions,packing
from topology import bits
from audit import beat
from types import SimpleNamespace
from a_posets import fundamental
orig=Chain.add
def safe_add(self,*args):
    if self.next%1000==0 and resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>3_000_000_000:raise MemoryError('3 GB guard')
    return orig(self,*args)
Chain.add=safe_add
results=[]
for shape in [(14,),(7,3),(3,3,3)]:
    start=time.monotonic();ps=vector_partitions(shape);N=len(ps);up=[0]*N;down=[0]*N
    for i,p in enumerate(ps):
        for j in range(i+1,N):
            if packing(p,ps[j]):up[i]|=1<<j;down[j]|=1<<i
    packing.cache_clear()
    P=SimpleNamespace(up=[v|(1<<i) for i,v in enumerate(up)],down=[v|(1<<i) for i,v in enumerate(down)])
    checked=0;cache={};nontrivial=0;pi1=0
    for i in range(N):
        if i%100==0:print('REPLAY',shape,i,checked,flush=True)
        for j in bits(up[i]):
            checked+=1;r=len(ps[i])-len(ps[j]);mask=up[i]&down[j]
            if r<=2:continue
            active=beat(P,mask)
            if bin(active).count('1')==1:continue
            if active not in cache:
                C,peaks=filtered_complex(ps,down,proper=list(bits(active)))
                H,_=C.homology();nontrivial+=1
                if r>=4:
                    f=fundamental(up,active);assert f['components']==1 and f['remaining']==0
                    pi1+=1
                cache[active]=H
            H=cache[active]
            assert all(k==r-2 and not v['torsion'] for k,v in H.items()),(shape,i,j,H)
    expected=json.load(open('audit_'+'_'.join(map(str,shape))+'.json'))['intervals'];assert checked==expected
    out=dict(shape=shape,intervals=checked,chain_complexes=nontrivial,pi1_certificates=pi1,seconds=time.monotonic()-start,peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    results.append(out);json.dump(results,open('positive_replay.json','w'));print(json.dumps(out),flush=True)
