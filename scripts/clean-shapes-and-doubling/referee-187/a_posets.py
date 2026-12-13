import itertools, json, sys, time

def make_poset(shape):
    r=len(shape)
    b=tuple(sorted(tuple(int(i==j) for i in range(r)) for j,m in enumerate(shape) for _ in range(m)))
    states={b}; layer={b}; edges={}
    while layer:
        nxt=set()
        for p in layer:
            out=set()
            for i in range(len(p)):
                for j in range(i+1,len(p)):
                    q=tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(tuple(x+y for x,y in zip(p[i],p[j])),)))
                    out.add(q)
            edges[p]=out
            nxt.update(out-states)
        states.update(nxt); layer=nxt
    ps=sorted(states,key=lambda p:(-len(p),p)); idx={p:i for i,p in enumerate(ps)}
    up=[0]*len(ps); down=[0]*len(ps)
    for i in reversed(range(len(ps))):
        for q in edges[ps[i]]:
            j=idx[q]; up[i]|=(1<<j)|up[j]
    for i,mask in enumerate(up):
        for j in bits(mask): down[j]|=1<<i
    return ps,up,down

def bits(v):
    while v:
        b=v&-v; yield b.bit_length()-1; v-=b

def core(up,down):
    active=((1<<len(up))-1)^1^(1<<(len(up)-1)); deleted=[]
    while True:
        change=False
        for i in list(bits(active)):
            lo=down[i]&active; hi=up[i]&active
            if lo:
                j=lo.bit_length()-1
                if lo&~(down[j]|(1<<j))==0:
                    deleted.append((i,j,'down')); active^=1<<i; change=True; continue
            if hi:
                j=(hi&-hi).bit_length()-1
                if hi&~(up[j]|(1<<j))==0:
                    deleted.append((i,j,'up')); active^=1<<i; change=True
        if not change: break
    return active,deleted

def face_counts(up,active):
    counts=[0]; vec={i:[1] for i in bits(active)}
    for i in reversed(list(bits(active))):
        v=vec[i]
        for j in bits(up[i]&active):
            w=vec[j]
            while len(v)<len(w)+1: v.append(0)
            for k,c in enumerate(w): v[k+1]+=c
        while len(counts)<len(v): counts.append(0)
        for k,c in enumerate(v): counts[k]+=c
    return counts

def fundamental(up,active):
    vertices=list(bits(active)); edges=[(i,j) for i in vertices for j in bits(up[i]&active)]
    parent={i:i for i in vertices}
    def find(x):
        while parent[x]!=x: parent[x]=parent[parent[x]]; x=parent[x]
        return x
    known=set(); cert=[]
    for e in edges:
        i,j=e; a,b=find(i),find(j)
        if a!=b: parent[a]=b; known.add(e)
    trees=sorted(known); comps=len({find(i) for i in vertices})
    triangles=[(i,j,k) for i,j in edges for k in bits(up[j]&active)]
    while True:
        old=len(known)
        for i,j,k in triangles:
            es=((i,j),(i,k),(j,k)); missing=[e for e in es if e not in known]
            if len(missing)==1: known.add(missing[0]); cert.append((missing[0],(i,j,k)))
        if old==len(known): break
    return dict(vertices=len(vertices),edges=len(edges),components=comps,tree=trees,relations=cert,remaining=len(edges)-len(known),triangles=len(triangles))

if __name__=='__main__':
    shapes=[tuple(map(int,a.split(','))) for a in sys.argv[1:]]
    for shape in shapes:
        t=time.monotonic(); ps,u,d=make_poset(shape); active,deleted=core(u,d)
        f=face_counts(u,active)
        result=dict(shape=shape,posets=len(ps),core=bin(active).count("1"),fvector=f,faces=sum(f)+1,deleted=deleted)
        if len(shape)==3:
            pi=fundamental(u,active); result['pi1']={k:v for k,v in pi.items() if k not in ['tree','relations']}
            with open('a_pi1_'+''.join(map(str,shape))+'.json','w') as out: json.dump(pi,out)
        with open('a_poset_'+''.join(map(str,shape))+'.json','w') as out: json.dump(dict(states=ps,up=[str(x) for x in u],down=[str(x) for x in d],active=str(active),result=result),out)
        print(json.dumps({k:v for k,v in result.items() if k!='deleted'}), 'seconds',time.monotonic()-t,flush=True)
