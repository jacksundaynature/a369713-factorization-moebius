# Section 8 (C5: rank-3 elements with one atom) and the C3 / C1 variants in the enumeration range
exec(open('r4.py').read().split("if __name__")[0])
d=Diag([1,3,3,3,3,3,5],[6,6,9]);r3=[v for v in range(len(d.I.E)) if d.Prk[v]==3]
one=[d.I.E[v] for v in r3 if d.ptype(v)[0]==1];print('C5 rank-3 elements',len(r3),'with one atom',one,'(expect value of {333,33}: (9,6,1,5))')
V=Counter()
for c in range(2,17):
    for x in range(1,c):
        e=2*c-x
        for p in range(1,49):
            for q in range(p,49):
                s=p+q;core={c,x,e}
                for u,v in ((x,e),(e,x)):
                    if s==c+v and key((p,q))!=key((c,v)) and not(p!=q and not({p,q}&core)):
                        if sumfree_reduced([c,c,c,x,e,p,q],[2*c,3*c,s]): V['C3 r=pp' if p==q else 'C3 r contains '+('x' if u in (p,q) else '?')]+=1
                if s not in(2*c,c+x,c+e) and ({p,q}&core) and sumfree_reduced([c,c,c,x,e,p,q],[2*c,3*c,s]): V['C1 with r sharing a core value']+=1
print(dict(V))
