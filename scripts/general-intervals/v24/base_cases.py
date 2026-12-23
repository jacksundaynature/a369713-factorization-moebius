from branch_test import *
cases=[('Delta',(1,3,3,3,5),(6,9)),('C1',(1,1,1,3,3,3,5),(2,6,9)),('C2',(1,2,5,5,5,8,12),(10,13,15)),('C3',(1,1,3,3,3,5,7),(6,8,9)),('C4',(1,1,3,3,3,3,5),(4,6,9)),('C5',(1,3,3,3,3,3,5),(6,6,9))]
for name,W,y in cases:
    A=Model(W,y); n=Counter(); rows=[]
    for beta in maps(A,A):
        z=check(A,A,beta)
        assert not z['failures']
        assert z['lifted']==z['allowed']
        moved=bool(z['moved']);n['aut']+=1;n['moved']+=moved;n['allowed']+=z['allowed'];n['blocked']+=z['blocked']
        tops=[]
        for R in A.R:
            if not any(A.cores[s][0] in down(R) for s in A.cores if beta[A.cores[s][1]]!=A.cores[beta[s]][1]): tops.append(R)
        rows.append({'atom_map':[(g,beta[A.q[(g,)]]) for g in sorted(A.M) if len(g)==2], 'moved':moved,'allowed_R':tops})
    print(json.dumps({'name':name,'model':summary(A),'totals':dict(n),'maps':rows}),flush=True)
