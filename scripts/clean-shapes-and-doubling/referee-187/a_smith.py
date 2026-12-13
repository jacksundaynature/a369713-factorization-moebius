"""Exact integer Smith reduction with smallest-entry Euclidean pivots."""
def diagonal(matrix):
    a=[list(map(int,r)) for r in matrix];m=len(a);n=len(a[0]) if m else 0;answer=[]
    for k in range(min(m,n)):
        best=None
        for i in range(k,m):
            for j in range(k,n):
                v=a[i][j]
                if v and (best is None or abs(v)<best[0]):best=(abs(v),i,j)
                if best is not None and best[0]==1:break
            if best is not None and best[0]==1:break
        if best is None:break
        _,i,j=best;a[k],a[i]=a[i],a[k]
        for row in a:row[k],row[j]=row[j],row[k]
        while True:
            changed=False
            for i in range(k+1,m):
                if a[i][k]:
                    q,r=divmod(a[i][k],a[k][k])
                    if q:
                        for j in range(k,n):a[i][j]-=q*a[k][j]
                    if r:
                        a[i],a[k]=a[k],a[i];changed=True;break
            if changed:continue
            for j in range(k+1,n):
                if a[k][j]:
                    q,r=divmod(a[k][j],a[k][k])
                    if q:
                        for i in range(k,m):a[i][j]-=q*a[i][k]
                    if r:
                        for row in a:row[j],row[k]=row[k],row[j]
                        changed=True;break
            if changed:continue
            bad=None;p=a[k][k]
            if abs(p)>1:
                for i in range(k+1,m):
                    if any(v%p for v in a[i][k+1:]):bad=i;break
            if bad is None:break
            for j in range(k,n):a[k][j]+=a[bad][j]
        answer.append(abs(a[k][k]))
    assert all(y%x==0 for x,y in zip(answer,answer[1:]));return answer

if __name__=='__main__':
    import random,sympy as sp
    from sympy.matrices.normalforms import smith_normal_form
    from sympy.polys.domains import ZZ
    rng=random.Random(18702)
    for t in range(500):
        m=rng.randint(1,10);n=rng.randint(1,10);a=[[rng.randint(-12,12) for j in range(n)] for i in range(m)]
        s=smith_normal_form(sp.Matrix(a),domain=ZZ);expected=[abs(int(s[i,i])) for i in range(min(s.shape)) if s[i,i]]
        assert diagonal(a)==expected
    print('500 exact Smith comparisons PASS')
