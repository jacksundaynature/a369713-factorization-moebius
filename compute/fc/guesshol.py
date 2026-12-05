import json, sys, sympy as sp
s=json.load(open(f'seq{sys.argv[1]}.json')); N=len(s)
n=sp.symbols('n')
for r in range(1,5):
  for d in range(0,6):
    unk=(r+1)*(d+1)
    rows=[]
    for a in range(0,N-r):
        rows.append([ sp.Integer(a)**k * s[a+j] for j in range(r+1) for k in range(d+1)])
    if len(rows) < unk+3: continue
    A=sp.Matrix(rows); ns=A.nullspace()
    if ns:
        v=ns[0]
        P=[sum(v[j*(d+1)+k]*n**k for k in range(d+1)) for j in range(r+1)]
        print("order",r,"deg",d,"eqs",len(rows),"unk",unk,[sp.factor(p) for p in P]); raise SystemExit
print("none")
