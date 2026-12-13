"""Independent top-cycle rank lower bounds from coloured path Boolean spheres."""
import itertools,json,random,sys


def pairing(path,target):
    n=len(path)
    ps=[0]
    ts=[0]
    for x in path:ps.append(ps[-1]+x)
    for x in target:ts.append(ts[-1]+x)
    # The first two target letters specify an unordered initial pair.
    dp=[int(ps[l+2]-ps[l]==ts[2]) for l in range(n-1)]
    for m in range(3,n+1):
        sign=(-1)**(m-2)
        dp=[(sign*dp[l+1]+dp[l]) if ps[l+m]-ps[l]==ts[m] else 0 for l in range(n-m+1)]
    return dp[0]


def make(a,b,count=250):
    n=a+b
    words=[]
    for blue in itertools.combinations(range(n),b):
        word=tuple(int(i in blue) for i in range(n))
        words.append(word)
    rng=random.Random(185)
    rng.shuffle(words)
    paths=words[:count]
    rng.shuffle(words)
    targets=[]
    seen=set()
    for w in words:
        key=tuple(sorted(w[:2]))+w[2:]
        if key not in seen:
            seen.add(key)
            targets.append(key)
            if len(targets)>=count:break
    matrix=[[pairing(path,t) for t in targets] for path in paths]
    prime=1000003
    pivots={}
    selected=[]
    for i,row in enumerate(matrix):
        v=[z%prime for z in row]
        for j in sorted(pivots):
            c=v[j]
            if c:
                w=pivots[j]
                v=[(z-c*u)%prime for z,u in zip(v,w)]
        j=next((j for j,z in enumerate(v) if z),None)
        if j is not None:
            inv=pow(v[j],prime-2,prime)
            pivots[j]=[(z*inv)%prime for z in v]
            selected.append(i)
    result=dict(shape=[a,b],paths=paths,targets=targets,matrix=matrix,prime=prime,
                selected_rows=selected,pivot_columns=sorted(pivots),rank=len(pivots))
    with open(f'top_cycles_{a}_{b}_185.json','w') as f:json.dump(result,f,separators=(',',':'))
    print(json.dumps(dict(shape=[a,b],rank=len(pivots),path_cycles=len(paths),test_chains=len(targets))),flush=True)
    return result


if __name__=='__main__':
    a=int(sys.argv[1])
    make(a,4)
