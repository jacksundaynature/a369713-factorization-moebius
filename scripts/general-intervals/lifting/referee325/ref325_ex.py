from ref325 import *
def rep(name,W,y):
    p=P(W,y);A=list(isos(p,p));print(name,'good',good(W,y),'real',sorted(realiz(W,y)),'n',p.n,'ranks',[len(l) for l in p.lev],'Aut',len(A),'Delta',len(p.delta),'mark orbits',[len({g[p.mark[t]] for g in A if g[t]==t}) for t in p.delta],'Xi-shielded',[any(p.at[s]==p.at[t] for s in p.xi) for t in p.delta],flush=True);return p,A
def mrg(W,*gs):
    L=list(W)
    for g in gs:
        for v in g:L.remove(v)
    return T(L+[sum(g) for g in gs])
for k in range(4):
    W=T([1,5]+[3]*(2*k+3));p,A=rep(f'F{k}',W,[6]*(k+1)+[9]);assert p.n==6*k+11
    cc,ccc,b,v=(3,3),(3,3,3),[(1,3),(3,5),(1,5)],(1,3,5);nm={}
    for j in range(k+2):
        nm['A',j]=mrg(W,*[cc]*j);nm['V',j]=mrg(W,v,*[cc]*j)
        for i in range(3): nm['B',i,j]=mrg(W,b[i],*[cc]*j)
        if j<=k: nm['H',j]=mrg(W,ccc,*[cc]*j)
    assert len(set(nm.values()))==len(nm)==p.n and set(nm.values())==set(p.rk)
    for q,Z in nm.items():
        j=q[-1];S=set()
        if q[0]=='A': S={('A',j-1)}
        if q[0]=='H': S={('A',j+1),('H',j-1)}
        if q[0]=='B': S={('A',j),(*q[:2],j-1)}
        if q[0]=='V': S={('B',i,j) for i in range(3)}|({('V',j-1),('H',j-1)} if j else set())
        S={nm[s] for s in S if s[-1]>=0};assert S==set(p.lc[Z]),q
    assert p.delta==[nm['V',1]] and p.mark[p.delta[0]]==nm['B',2,0]
    print('  cover table exact; moved by nontrivial automorphisms:',sorted(sum(g[z]!=z for z in g) for g in A))
p,A=rep('P14',[1,3,3,3,3,5],[9,9]);t=p.delta[0]
for u in p.lev[3]: print('  rank3',u,'LC',sorted(p.lc[u]))
print('  outer atoms',p.outer(t),'mark',p.mark[t],'moved',[sum(g[z]!=z for z in g) for g in A])
for n,W,y in [('C1',[1]*3+[3]*3+[5],[2,6,9]),('C2',[1,2,5,5,5,8,12],[10,13,15]),('C3',[1,1,3,3,3,5,7],[6,8,9]),('C4',[1,1]+[3]*4+[5],[4,6,9]),('C5',[1]+[3]*5+[5],[6,6,9])]: rep(n,W,y)
rep('F0xF0',[1,3,3,3,5]+[100,300,300,300,500],[6,9,600,900])
rep('F0xF1',[1,3,3,3,5]+[100]+[300]*5+[500],[6,9,600,600,900])
rep('F0xchain',[1,3,3,3,5,50,50],[6,9,100])
