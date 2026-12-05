import json, sys, sympy as sp
v=sys.argv[1]
s=json.load(open(f'seq{v}ext.json'))[:60]
N=len(s)
x=sp.symbols('x')
f=sum(sp.Integer(s[i])*x**i for i in range(N))
def series_pow(j):
    return sp.Poly(sp.expand(f**j),x).all_coeffs()[::-1]
pw=[ [1]+[0]*(N-1) ]
cur=[sp.Integer(c) for c in [1]+[0]*(N-1)]
F=[sp.Integer(c) for c in s]
def mul(A,B):
    C=[0]*N
    for i,a in enumerate(A):
        if a==0: continue
        for j in range(N-i): C[i+j]+=a*B[j]
    return C
pw=[cur]
for j in range(1,6): pw.append(mul(pw[-1],F))
for df in range(1,6):
  for dx in range(1,8):
    nun=(df+1)*(dx+1)
    if nun>N-2: continue
    # unknown c[j][i]: sum_j sum_i c x^i f^j = 0 mod x^N
    cols=[]
    for j in range(df+1):
        for i in range(dx+1):
            col=[0]*i+pw[j][:N-i]
            cols.append(col)
    A=sp.Matrix(N,len(cols),lambda r,c: cols[c][r])
    ns=A.nullspace()
    if ns:
        vec=ns[0]; vec=vec/ sp.gcd(list(vec)) if False else vec
        y=sp.symbols('y')
        P=sum(vec[j*(dx+1)+i]*x**i*y**j for j in range(df+1) for i in range(dx+1))
        print("df",df,"dx",dx,"unknowns",nun,"eqs",N, sp.factor(sp.nsimplify(P)))
        raise SystemExit
print("none")
