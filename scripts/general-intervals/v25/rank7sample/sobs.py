# Observation S: conditions (M) and (9) of ANS-340 sections 5-6, own code on top of MARKS/graph/core.py
exec(open('tw.py').read())
PC={}
def cparts(C):              # all set partitions of the class C, as multisets of block sums
    if C not in PC:
        def rec(L):
            if not L: yield ();return
            h,r=L[0],L[1:]
            for k in range(len(r)+1):
                for idx in combinations(range(len(r)),k):
                    s=h+sum(r[i] for i in idx)
                    for q in rec([r[i] for i in range(len(r)) if i not in idx]): yield (s,)+q
        PC[C]={key(p) for p in rec(list(C))}
    return PC[C]
def branch(R):
    cur={()}
    for C in R: cur={key(a+b) for a in cur for b in cparts(key(C))}
    return cur
def sidereals(W,y,c,x,e):
    out=[]
    for r in {tuple(sorted(key(C) for C in r)) for r in reals(W,y)}:
        n=Counter(r)
        if (n[(c,c,c)] and n[key((x,e))]) or (n[(c,c)] and n[key((c,x,e))]): continue
        out.append(r)
    return out
def Scond(W,y,c,x,e,noside=False):
    W0=ms_sub(W,[c,c,c,x,e]);y0=ms_sub(y,[2*c,3*c])
    P0=[Z for L in interval(W0,y0)[0] for Z in L] if y0 else [()]
    st={'0':(c,c,c,x,e),'k':(2*c,c,x,e),'h':(3*c,x,e),'v':(c+x+e,c,c),'t':(3*c,x+e),
        'xe':(x+e,c,c,c),'cx':(c+x,c,c,e),'ce':(c+e,c,c,x),'kxe':(2*c,x+e,c),'kcx':(2*c,c+x,e),'kce':(2*c,c+e,x)}
    fib={}
    for d,v in st.items():
        for z in P0: fib.setdefault(key(v+tuple(z)),set()).add(d)
    side=[] if noside else sidereals(W,y,c,x,e)
    B=set()
    for r in side: B|=branch(r)
    res={}
    for b in ('cx','ce'):
        lab=lambda d:1 if d in('xe','kxe') else 2 if d in(b,'k'+b) else 0
        mono=all(len({lab(d) for d in F})==1 for F in fib.values())
        av=not any(u in B and any(lab(d) for d in F) for u,F in fib.items())
        res[b]=(mono,av)
    return res,len(side)
