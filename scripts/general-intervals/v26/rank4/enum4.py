# enum.py part nparts cmax N : presentations containing a Delta core c^3xe (x<c, e=2c-x), integer values
#  (i) W=c^3xe+pq, y={2c,3c,p+q}, p<=q<=N   (ii) W=c^3xe+h, y={2c+h,3c} or {2c,3c+h}, h<=N   (iii) W=c^3xe, y={5c}
# checks: realization list of Section 2; predicted model of 3.1 / 5.1; diagram isomorphic (D->P) to the standard model; attachments not C_i
import sys,time
exec(open('r4.py').read().split("if __name__")[0])
M={'C1':([1,1,1,3,3,3,5],[2,6,9]),'C2':([1,2,5,5,5,8,12],[10,13,15]),'C3':([1,1,3,3,3,5,7],[6,8,9]),'C4':([1,1,3,3,3,3,5],[4,6,9]),'C5':([1,3,3,3,3,3,5],[6,6,9])}
def cgraph(d):
    n=len(d.D);G=[set(j for j in range(n) if i in d.lc[j]) | {n+d.q[i]} for i in range(n)]+[set(n+b for b in S) for S in d.Puc]
    col=[(0,rk(F)) for F in d.D]+[(1,r) for r in d.Prk];return G,col
MD={k:Diag(*v) for k,v in M.items()};MG={k:cgraph(d) for k,d in MD.items()}
def isoP(d,e):
    if len(d.I.E)!=len(e.I.E): return False
    return bool(isos(d.Puc,e.Puc,d.Prk,e.Prk,first=True))
def isoD(d,e):
    if len(d.D)!=len(e.D) or len(d.I.E)!=len(e.I.E): return False
    G1,c1=cgraph(d);G2,c2=cgraph(e);m={c:k for k,c in enumerate(sorted(set(c1)|set(c2)))}
    return bool(isos(G1,G2,[m[c] for c in c1],[m[c] for c in c2],first=True))
def predict(c,x,e,p,q):
    s=p+q;r=key((p,q));core={c,x,e}
    if s==2*c: return 'C5' if r==(c,c) else 'X19' if r==key((x,e)) else 'DD'
    for u,v in ((x,e),(e,x)):           # s = c+v : h = u p q
        if s==c+v:
            if r==key((c,v)): return 'C4'
            if p!=q and not ({p,q}&core): return 'C2'
            return 'C3'
    return 'C1'
part,np_,cmax,N=map(int,sys.argv[1:5]);T0=time.time();C=Counter();bad=[];k=-1
for c in range(2,cmax+1):
    for x in range(1,c):
        e=2*c-x;k+=1
        if k%np_!=part: continue
        for p in range(1,N+1):
            for q in range(p,N+1):
                W=[c,c,c,x,e,p,q];y=[2*c,3*c,p+q]
                if not sumfree_reduced(W,y): continue
                d=Diag(W,y);s=p+q
                exp={tuple(sorted(key(g) for g in r)) for r in ([(c,c,c),(x,e),(p,q)],[(c,c),(c,x,e),(p,q)])}
                if s==2*c: exp.add(tuple(sorted([key((c,p,q)),(c,c),key((x,e))])))
                if s==c+e: exp.add(tuple(sorted([key((x,p,q)),(c,c),key((c,e))])))
                if s==c+x: exp.add(tuple(sorted([key((e,p,q)),(c,c),key((c,x))])))
                got={tuple(sorted(grp(r))) for r in d.R}
                pr=predict(c,x,e,p,q);ok_r=got==exp
                if pr in MD: ok_m=isoD(d,MD[pr])
                else: ok_m=(len(d.I.E)==19 and len(d.D)==21) if pr=='X19' else sum(1 for v in range(len(d.I.E)) if d.Prk[v]==3 and d.ptype(v)==(4,(1,2,2,2,3)))>=2
                others=[k2 for k2 in MD if k2!=pr and isoP(d,MD[k2])]
                C[('pair',pr,ok_r,ok_m,tuple(others))]+=1
                if not(ok_r and ok_m) or others: bad.append((W,y,pr,ok_r,ok_m,others))
        for h in range(1,N+1):
            for y in ([2*c+h,3*c],[2*c,3*c+h]):
                W=[c,c,c,x,e,h]
                if not sumfree_reduced(W,y): continue
                d=Diag(W,y);hit=[k2 for k2 in MD if isoP(d,MD[k2])];C[('attach','3c' if y[1]!=3*c else '2c',len(d.I.E) if h==c else '-',tuple(hit))]+=1
                if hit: bad.append((W,y,'attach',hit))
        W=[c,c,c,x,e];y=[5*c]
        if sumfree_reduced(W,y):
            d=Diag(W,y);hit=[k2 for k2 in MD if isoP(d,MD[k2])];C[('five',tuple(hit))]+=1
for kk,v in sorted(C.items(),key=str): print(v,kk)
print('exceptions',len(bad),bad[:5],'%.0fs'%(time.time()-T0))
