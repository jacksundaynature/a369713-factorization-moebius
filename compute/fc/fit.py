import json
from fractions import Fraction as Fr
D=json.load(open('f2a1b.json'))
def col(a):
    seq=[]
    for k in sorted(map(int,D)):
        if 2*a<=k: seq.append((k-2*a, D[str(k)][a]))
    return seq
def solve(A,b):
    n=len(A); m=len(A[0]); M=[row[:]+[bb] for row,bb in zip(A,b)]
    r=0; piv=[]
    for c in range(m):
        p=None
        for i in range(r,n):
            if M[i][c]!=0: p=i;break
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(n):
            if i!=r and M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    for i in range(r,n):
        if M[i][m]!=0: return None
    sol=[Fr(0)]*m
    for i,c in enumerate(piv): sol[c]=M[i][m]/M[i][c]
    return sol
for a in range(2,7):
    s=col(a); vals=[Fr(v) for _,v in s]; b0=s[0][0]
    found=None
    for r in range(1,9):
        rows=[];rhs=[]
        for n in range(r,len(vals)):
            rows.append([vals[n-i] for i in range(1,r+1)]+[Fr(1)]); rhs.append(vals[n])
        if len(rows) < r+1+3: break
        sol=solve(rows,rhs)
        if sol is not None: found=(r,sol);break
    print(a, "b from",b0,"len",len(vals), "rec:", found and (found[0],[str(x) for x in found[1]]))
print("--- with skipping")
for a in range(2,7):
    s=col(a); allv=[Fr(v) for _,v in s]
    res=None
    for skip in range(0,10):
        vals=allv[skip:]
        for r in range(1,9):
            rows=[];rhs=[]
            for n in range(r,len(vals)):
                rows.append([vals[n-i] for i in range(1,r+1)]+[Fr(1)]); rhs.append(vals[n])
            if len(rows) < r+1+4: break
            sol=solve(rows,rhs)
            if sol is not None: res=(skip,r,[str(x) for x in sol]);break
        if res: break
    print(a,res)
