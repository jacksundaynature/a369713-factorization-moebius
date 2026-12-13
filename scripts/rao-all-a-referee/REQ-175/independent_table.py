"""Independent T1--T4 checker operating only on builtin data files.

No imports from author programs. P4 is in row-major ordered-pair order with
the diagonal omitted; concrete cross-checks below also validate this decoding.
"""
import argparse
from collections import Counter,defaultdict
from itertools import product
import hashlib
import json
import random
import resource
import signal
import time
from inspect_data import read,SOURCE
import independent_local as loc

def encoded(x,a,cd=4,cs=6):
    shape,f,d,s = loc.pattern(x,a,cd,cs)
    return len(x[0]),f,d+s

def near(t):
    n,f,vals=t
    s=vals[6] if n==3 else vals[n]
    return s+f+n-1<=2

def rep(t,rs):
    r,s=rs
    n,f,_=t
    c={1:(3,),2:(2,1),3:(1,1,1)}[n]
    x=loc.canonical(tuple(zip(r,c)),f)
    return x,loc.weight(x)+s

def box(cd,cs):
    out=set()
    zero=set()
    for n in (1,2,3):
        for f in (0,1):
            if n==3:
                params=((r,g,h,s) for s in range(3*cs+cd+1)
                        for g in range(s+cs+1) for h in range(s+cs+1)
                        for r in range(cd+1))
                states=((loc.canonical(((r,1),(r+g,1),(r+g+h,1)),f),s) for r,g,h,s in params)
            elif n==2:
                states=((loc.canonical(((r,2),(q,1)),f),s) for r,q,s in product(range(cd+1),range(cd+1),range(cs+1)))
            else:
                states=(((((r,3),),f),s) for r,s in product(range(1,cd+1),range(cs+1)))
            for x,s in states:
                if loc.valid(x):
                    a=loc.weight(x)+s
                    t=encoded(x,a,cd,cs)
                    out.add(t)
                    if a==0:
                        zero.add(t)
    return out,zero

def read_chunks(folder,glob):
    out={}
    files=sorted((SOURCE/folder).glob(glob))
    assert files
    for path in files:
        data=read(path)
        assert not (out.keys() & data.keys()),('duplicate type',path)
        out.update(data)
    return out,files

def concrete_signature_check(t,rs,sig,trans):
    x,a=rep(t,rs)
    if near(t):
        assert sig==('near_top',)
        return
    own=loc.signature(x,a)
    rho=encoded(x,a,6,8)
    tau,links=trans[rho]
    assert tau==t
    aa,cc,p3,p4=sig
    assert set(aa)==set(own[0])
    atom_ix={d:i for i,d in enumerate(own[0])}
    mapping={d:dict(zip(cov,translated)) for d,cov,child,translated in links}
    own_pairs={(i,j):vectors for i,j,vectors in own[3]}
    for j,dj in enumerate(aa):
        jj=atom_ix[dj]
        child_ix={d:k for k,d in enumerate(own[1][jj])}
        assert set(mapping[dj])==set(cc[j])
        assert set(mapping[dj].values())==set(own[1][jj])
        indices=[child_ix[mapping[dj][z]] for z in cc[j]]
        for i,di in enumerate(aa):
            ii=atom_ix[di]
            assert tuple(own[2][ii][jj][k] for k in indices)==p3[i][j],('concrete p3',t,i,j)
            if i!=j:
                slot=i*(len(aa)-1)+j-(j>i)
                expected={tuple(v[k] for k in indices) for v in own_pairs[ii,jj]}
                assert expected==set(p4[slot]),('concrete p4',t,i,j)

def main(sample,seed,semantics):
    started=time.monotonic()
    signal.alarm(840)
    cert=read(SOURCE/'cert_types.pkl')
    assert (cert['Cd'],cert['Cs'])==(4,6)
    table=cert['table']
    coarse=read(SOURCE/'types_4_6.pkl')
    fine=read(SOURCE/'types_6_8.pkl')
    sig,sigfiles=read_chunks('sigA2','*.pkl')
    trans,trfiles=read_chunks('transC','*.pkl')
    zero={}
    for cd,cs,stored in ((4,6,coarse),(6,8,fine)):
        keys,z=box(cd,cs)
        assert keys==set(stored),('box coverage',cd,cs)
        for t,rs in stored.items():
            x,a=rep(t,rs)
            assert loc.valid(x) and encoded(x,a,cd,cs)==t
        zero[str((cd,cs))]=len(z)
    assert set(coarse)==set(sig)
    assert set(fine)==set(trans)
    counts=Counter()
    refinements=defaultdict(list)
    for rho,(tau,links) in trans.items():
        x,a=rep(rho,fine[rho])
        assert tau==encoded(x,a)
        if near(tau):
            assert links=='near_top' and sig[tau]==('near_top',)
            continue
        aa,cc,p3,p4=sig[tau]
        assert tuple(row[0] for row in links)==aa
        assert tuple(row[1] for row in links)==cc
        refinements[tau].append(links)
        parent=dict(loc.moves(x,a))
        assert set(parent)==set(aa)
        for d,cov,child,translated in links:
            assert len(cov)==len(translated)==len(set(translated))
            y=parent[d]
            assert child==encoded(y,a),('concrete transition type',rho,d)
            ownchild=dict(loc.moves(y,a))
            assert set(translated)==set(ownchild),('concrete child descriptors',rho,d)
            if not near(child):
                assert set(translated)==set(sig[child][0])
            counts['transition_rows']+=1
        counts['non_near_fine_types']+=1
    print(json.dumps({'coverage':{'coarse_types':len(coarse),'fine_types':len(fine),'extra_a0_types':zero},'transitions':dict(counts)}),flush=True)
    for t,entry in sig.items():
        if near(t):
            assert entry==('near_top',)
            continue
        aa,cc,p3,p4=entry
        n=len(aa)
        assert len(set(aa))==n and len(cc)==len(p3)==n and len(p4)==n*(n-1)
        for i in range(n):
            assert len(set(cc[i]))==len(cc[i]) and len(p3[i])==n
            for j in range(n):
                assert len(p3[i][j])==len(cc[j]) and all(type(v)is bool for v in p3[i][j])
                if i==j:
                    assert all(p3[i][j])
                else:
                    slot=i*(n-1)+j-(j>i)
                    assert p4[slot]
                    assert all(len(vec)==len(cc[j]) and all(type(v)is bool for v in vec) for vec in p4[slot])
    rootkeys=set()
    for a in range(1,19):
        t=encoded(( ((0,1),)*3,0),a)
        assert (t,frozenset()) in table or near(t),('root',a)
        rootkeys.add((t,frozenset()))
    assert set(cert['roots'])=={t for t,f in rootkeys}
    keys=list(table)
    rng=random.Random(seed)
    if sample:
        keys=rng.sample(keys,min(sample,len(keys)))
        keys=list(dict.fromkeys(keys+list(rootkeys)))
    for number,(tau,forced) in enumerate(keys):
        order=table[tau,forced]
        aa,cc,p3,p4=sig[tau]
        n=len(aa)
        assert len(order)==n and len(set(order))==n and set(order)==set(aa),('T1 permutation',tau,forced)
        assert forced<=set(aa) and set(order[:len(forced)])==forced,('T1 prefix',tau,forced)
        ix={d:i for i,d in enumerate(aa)}
        fj={}
        earlier=[]
        for d in order:
            j=ix[d]
            selected=tuple(k for k in range(len(cc[j])) if any(p3[i][j][k] for i in earlier))
            fj[d]=selected
            for i in earlier:
                slot=i*(n-1)+j-(j>i)
                for vec in p4[slot]:
                    assert any(vec[k] for k in selected),('T2',tau,forced,i,j,vec)
                    counts['p4_vectors_checked']+=1
                counts['ordered_atom_pairs_checked']+=1
            earlier.append(j)
        for links in refinements[tau]:
            for d,cov,child,translated in links:
                forced_child=frozenset(translated[k] for k in fj[d])
                assert near(child) or (child,forced_child) in table,('T3',tau,forced,d,child,forced_child)
                counts['child_links_with_fine_multiplicity']+=1
            counts['entry_fine_refinement_checks']+=1
        # Count distinct child keys across fine refinements for each atom.
        for d in order:
            childkeys=set()
            for links in refinements[tau]:
                row=links[ix[d]]
                childkeys.add((row[2],frozenset(row[3][k] for k in fj[d])))
            counts['distinct_child_links_per_entry_atom']+=len(childkeys)
        counts['entries_checked']+=1
        if (number+1)%25000==0:
            print(json.dumps({'entries_progress':number+1}),flush=True)
    semantic_keys=rng.sample([t for t in coarse if not near(t)],semantics)
    semantic_keys=list(dict.fromkeys(semantic_keys+[t for t,f in rootkeys]))
    for t in semantic_keys:
        concrete_signature_check(t,coarse[t],sig[t],trans)
    counts['concrete_signature_checks']=len(semantic_keys)
    counts['root_values_checked']=18
    counts['distinct_root_entries']=len(rootkeys)
    counts['failures']=0
    sources=[SOURCE/'cert_types.pkl',SOURCE/'types_4_6.pkl',SOURCE/'types_6_8.pkl']+sigfiles+trfiles
    digest={str(p.relative_to(SOURCE)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}
    print(json.dumps({'result':dict(counts),'seed':seed,'elapsed_seconds':round(time.monotonic()-started,3),
                      'maxrss_bytes_macos':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'sha256':digest}),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--sample',type=int,default=0,help='0 means every entry')
    parser.add_argument('--seed',type=int,default=175)
    parser.add_argument('--semantics',type=int,default=256)
    args=parser.parse_args()
    main(args.sample,args.seed,args.semantics)
