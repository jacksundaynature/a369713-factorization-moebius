import ast,csv,json,pathlib,re
from witness_checks import run_upper
ROOT=pathlib.Path(__file__).resolve().parent
PUBLIC=pathlib.Path('research/public/a369713-factorization-moebius')
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def product(*args):
    c=[1]
    for a in args:c=mul(c,a)
    return c
def sparse(d):
    a=[0]*(max(d)+1)
    for k,v in d.items():a[k]=v
    return a
def series(p,q,n):
    assert q[0]==1
    a=[]
    for i in range(n+1):a.append((p[i] if i<len(p) else 0)-sum(q[j]*a[i-j] for j in range(1,min(i,len(q)-1)+1)))
    return a
P2=[-1,0,1,1];Q2=product([1,1],[1,0,-1,0,-1])
P3=sparse({1:-1,2:-1,4:-1,5:-2,6:1,7:6,8:4,10:-3,11:-2})
Q3=product([1,1],[1,1],[1,1],[1,0,0,-1],sparse({0:1,3:3,6:-1,9:-1}))
text=(PUBLIC/'reviews/ANS-119-codex-rows.md').read_text()
P4=ast.literal_eval(re.search(r'coefficients of.*?ascending order, are\s*```text\s*(\[.*?\])',text,re.S).group(1))
Q4=product([1,-1],[1,1],[1,1],[1,1],[1,1],sparse({0:1,4:1}),[1,0,-1,0,-1],[1,0,-1,0,-1],sparse({0:1,4:-3,8:-1,12:1}),sparse({0:1,4:-5,8:-16,12:7,16:17,20:-8,24:-2,28:1}))
data={}
for row in csv.DictReader((PUBLIC/'data/nu_table.csv').open()):
    data[int(row['a']),int(row['b'])]=int(row['nu'])
rows=[]
for b,p,q in [(2,P2,Q2),(3,P3,Q3),(4,P4,Q4)]:
    coeff=series(p,q,20-b)
    for a in range(21-b):
        result=run_upper(f'gf_{a}_{b}',[1]*a+[a+1]*b,coeff[a])
        rows.append(dict(a=a,b=b,nu=result['mu'],gf=True))
for b in range(5,8):
    for a in range(b,21-b):
        expected=data.get((a,b),data.get((b,a)))
        result=run_upper(f'data_{a}_{b}',[1]*a+[a+1]*b,expected)
        rows.append(dict(a=a,b=b,nu=result['mu'],gf=False))
(ROOT/'row_comparison.json').write_text(json.dumps(rows,indent=2))
