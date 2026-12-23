# faster interval(): elements = union of the branch images of the realizations; covers = merge of two entries inside that set
interval0=interval
def interval(W,y):
    W=key(W);y=key(y);S=set()
    for r in {tuple(sorted(key(C) for C in r)) for r in reals(W,y)}: S|=branch(r)
    lv={}
    for Z in S: lv.setdefault(len(Z),set()).add(Z)
    up={}
    for Z in S:
        if Z==y: continue
        s=set()
        for i,j in {(a,b):(i,j) for (i,a),(j,b) in combinations(enumerate(Z),2)}.values():
            u=key(Z[:i]+Z[i+1:j]+Z[j+1:]+(Z[i]+Z[j],))
            if u in S: s.add(u)
        up[Z]=s
    return [lv[k] for k in sorted(lv,reverse=True)],up
