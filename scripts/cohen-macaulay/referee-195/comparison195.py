"""Chain-orbit correction complexes for the marked-colour comparison."""
from audit195 import *

def audit(m):
    start=time.monotonic(); Q=Poset((2,)*m); P=Poset((2,)*(m-1)+(1,1))
    def recol(p):return tuple(sorted(w[:-2]+(w[-2]+w[-1],) for w in p))
    def swap(p):return tuple(sorted(w[:-2]+(w[-1],w[-2]) for w in p))
    pi=[Q.idx[recol(p)] for p in P.p]; tau=[P.idx[swap(p)] for p in P.p]
    lifts=[[] for _ in Q.p]
    for i,j in enumerate(pi):lifts[j].append(i)
    def canon(c):return min(c,tuple(tau[i] for i in c))
    ambiguous={}; chains_seen=[0]*(2*m)
    def visit(c,orbits):
        chains_seen[len(c)]+=1
        if len(orbits)>1:ambiguous[c]=sorted(orbits)
        for z in bits(Q.up[c[-1]] & ~(1<<(Q.n-1))):
            nxt={canon(a+(b,)) for a in orbits for b in lifts[z] if (P.up[a[-1]]>>b)&1}
            assert nxt
            visit(c+(z,),nxt)
    for v in range(1,Q.n-1):visit((v,),{canon((i,)) for i in lifts[v]})
    basis=[[] for _ in chains_seen]; ids=[{} for _ in chains_seen]
    for c,orbits in ambiguous.items():
        d=len(c)
        for a in orbits[1:]:ids[d][(c,a)]=len(basis[d]);basis[d].append((c,a))
    boundary=[[] for _ in basis]
    for d in range(1,len(basis)):
        for c,a in basis[d]:
            ref=ambiguous[c][0]; col={}
            for j in range(d):
                face=c[:j]+c[j+1:]
                if face not in ambiguous:continue
                for src,sgn in [(a,1),(ref,-1)]:
                    sub=canon(src[:j]+src[j+1:]); key=(face,sub)
                    if key not in ids[d-1]:continue
                    r=ids[d-1][key]; col[r]=col.get(r,0)+sgn*((-1)**j)
            boundary[d].append({r:a for r,a in col.items() if a})
    for d in range(2,len(basis)):
        for col in boundary[d]:
            sq={}
            for r,a in col.items():
                for s,b in boundary[d-1][r].items():sq[s]=sq.get(s,0)+a*b
            assert not any(sq.values())
    rows=[]; total=0
    for v in range(1,Q.n):
        if not any(w[-1]==2 for w in Q.p[v]):continue
        select=[{i for i,(c,a) in enumerate(bb) if (Q.down[v]>>c[-1])&1} for bb in basis]
        n=list(map(len,select)); ranks=[0]*len(n); tors=[[] for _ in n]
        for d in range(1,len(n)):
            ranks[d],tors[d]=smith_stream(boundary[d][i] for i in select[d])
        for d in range(len(n)-1):
            assert n[d]==ranks[d]+ranks[d+1] and not tors[d+1],(m,v,d,n,ranks,tors)
        total+=sum(n);rows.append({'upper':v,'kernel_cells':sum(n),'status':'acyclic'})
    out={'m':m,'target_elements':Q.n,'source_elements':P.n,'target_chains':sum(chains_seen),
         'whole_kernel_cells':sum(map(len,basis)),'intervals':len(rows),'interval_kernel_cells':total,
         'seconds':time.monotonic()-start,'rss':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'records':rows}
    (ROOT/('comparison'+str(m)+'.json')).write_text(json.dumps(out,indent=2))
    print({k:v for k,v in out.items() if k!='records'},flush=True)

if __name__=='__main__':
    for m in map(int,sys.argv[1:]):audit(m)
