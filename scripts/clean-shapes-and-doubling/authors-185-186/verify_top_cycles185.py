"""Replay path-cycle evaluations and a nonsingular finite-field minor."""
import functools,itertools,json


def recursive_pairing(path,target):
    prefix=[0]
    for x in target:prefix.append(prefix[-1]+x)
    @functools.lru_cache(None)
    def rec(l,r):
        m=r-l
        if sum(path[l:r])!=prefix[m]:return 0
        if m==2:return 1
        return (-1)**(m-2)*rec(l+1,r)+rec(l,r-1)
    return rec(0,len(path))


def brute_pairings(path):
    n=len(path)
    out={}
    for order in itertools.permutations(range(n-1)):
        chosen=set()
        totals=[]
        good=True
        for edge in order:
            chosen.add(edge)
            lo,hi=min(chosen),max(chosen)
            if hi-lo+1!=len(chosen):
                good=False
                break
            totals.append(sum(path[lo:hi+2]))
        if good:
            sign=(-1)**sum(order[i]>order[j] for i in range(n-1) for j in range(i+1,n-1))
            key=tuple(totals)
            out[key]=out.get(key,0)+sign
    return out


def replay(a):
    C=json.load(open(f'top_cycles_{a}_4_185.json'))
    n=a+4
    for path in C['paths']:
        assert len(path)==n and sum(path)==4
    for target in C['targets']:
        assert len(target)==n and sum(target)==4
    for path,row in zip(C['paths'],C['matrix']):
        assert row==[recursive_pairing(tuple(path),tuple(t)) for t in C['targets']]
    ids=C['selected_rows'];cols=C['pivot_columns'];p=C['prime']
    assert p==1000003
    assert all(p%d for d in range(2,1001))  # Exact primality check.
    A=[[C['matrix'][i][j]%p for j in cols] for i in ids]
    assert len(A)==len(cols)==C['rank']
    det=1
    for j in range(len(A)):
        i=next(i for i in range(j,len(A)) if A[i][j])
        if i!=j:A[i],A[j]=A[j],A[i];det=-det
        v=A[j][j]
        det=det*v%p
        inv=pow(v,p-2,p)
        for i in range(j+1,len(A)):
            c=A[i][j]*inv%p
            if c:
                for k in range(j,len(A)):A[i][k]=(A[i][k]-c*A[j][k])%p
    assert det%p
    if a==4:
        for path in C['paths'][:10]:
            direct=brute_pairings(path)
            for t in C['targets']:
                key=tuple(sum(t[:m]) for m in range(2,n+1))
                assert recursive_pairing(tuple(path),tuple(t))==direct.get(key,0)
    result=dict(shape=C['shape'],rank_lower_bound=C['rank'],prime=p,minor_determinant=det%p,
                all_matrix_entries_replayed=True,brute_permutation_checks=(50400 if a==4 else 0))
    print(json.dumps(result),flush=True)
    return result


if __name__=='__main__':
    r=[replay(4),replay(18)]
    json.dump(r,open('top_cycles_verified185.json','w'),indent=2)
