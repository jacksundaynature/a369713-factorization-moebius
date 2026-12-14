import json,math,sympy as s
from pathlib import Path
R={tuple((r:=json.loads(l))['shape']):r['W'] for l in open('ranks30.jsonl')}
def at(v,k):return v[k] if 0<=k<len(v) else 0
def transform(a,x):
 if a==3:return [at(x,k-3)+(k-1)*at(x,k-2)+k*(k+1)//2*at(x,k-1)+math.comb(k+2,3)*at(x,k) for k in range(len(x)+3)]
 return [at(x,k-4)+(k-2)*at(x,k-3)+(1+k*(k-1)//2)*at(x,k-2)+math.comb(k+2,3)*at(x,k-1)+math.comb(k+3,4)*at(x,k) for k in range(len(x)+4)]
x=[1];checks=0
for j in range(1,501):
 x=[0]+[at(x,k-1)+k*at(x,k) for k in range(1,j+1)]
 for a in (3,4):
  y=transform(a,x);assert all(y[k]**2>=y[k-1]*y[k+1] for k in range(2,len(y)-1));checks+=1
  if j+a<=30:assert y==R[(1,)*j+(a,)]
# Compact symbolic coefficient certificates used in the answer.
k,u,z,v,w=s.symbols('k u z v w');q=s.symbols('q')
x3={-4:u*u/v**2,-3:u/v,-2:1,-1:v,0:z*v*v,1:z*z*v**3}
def Y3(d):
 i=k+d
 return x3[d-3]+(i-1)*x3[d-2]+i*(i+1)/2*x3[d-1]+i*(i+1)*(i+2)/6*x3[d]
c3={
1:36*k*u*(1-u),
2:18*((k-2)*(k-1)+6*k*u-(k+1)*(k+2)*u*u*z),
3:6*(k*(k-1)*(2*k+5)-(k+1)*(k+2)*(k-6)*u*z-(k+1)*(k+2)*(k+3)*(u*z)**2),
4:3*(k+1)*(k*k*(k+5)+k*(k+2)*(k-1)*z-2*(k-2)*(k+2)*(k+3)*u*z*z),
5:3*k*z*(k+1)*(k+2)*((k+1)**2*(1-z)+4*z),
6:3*k*z*z*(k+1)**2*(k+2)}
assert s.expand(36*v*v*(Y3(0)**2-Y3(-1)*Y3(1))-sum(c*v**i for i,c in c3.items()))==0
x4={-5:u*u/v**2,-4:u/v,-3:1,-2:v,-1:z*v*v,0:z*z*w*v**3,1:z**3*w*w*v**4}
def Y4(d):
 i=k+d
 return x4[d-4]+(i-2)*x4[d-3]+(1+i*(i-1)/2)*x4[d-2]+i*(i+1)*(i+2)/6*x4[d-1]+i*(i+1)*(i+2)*(i+3)/24*x4[d]
A6=3*(k**4+4*k**3-5*k*k-8*k+48)
B6=2*k**4-2*k*k+48*k
C6=k*(k**3+12*k*k+5*k+6)
A5=(k-3)*(k+2)*(k+3)*(k+4)
B5=2*(k+2)*(k+3)*(k-4)
C5=k*(k**3+4*k*k+k+18)
A4=(k+1)*(k+2)*(k+3)*(k+4)
B4=2*(k+1)*(k+2)*(k+3)*(k-6)
C4=k**4+18*k**3-49*k*k-18*k-48
D4=2*(k**4-4*k**3+17*k*k-14*k+12)
A3=(k+1)*(k+2)*(k+3)
B3=k**3-12*k*k-7*k-18
C3=2*(k-3)*(k*k+2)
c4={
1:576*(k-1)*u*(1-u),
2:288*((k-4)*(k-1)+(6*k-2)*u-(k*k+k+2)*u*u*z),
3:96*(C3-B3*u*z-A3*w*(u*z)**2),
4:24*(D4+z*(C4-B4*u*w*z-A4*(u*w*z)**2)),
5:24*z*(k+1)*(C5+B5*w*z-A5*u*(w*z)**2),
6:4*z*z*(k+1)*(k+2)*(C6+B6*w-A6*z*w*w),
7:4*k*w*z**3*(k+1)**2*(k+2)*(k+3)*((k+1)*(k+2)*(1-w)+6*w),
8:4*k*w*w*z**4*(k+1)**2*(k+2)**2*(k+3)}
assert s.expand(576*v*v*(Y4(0)**2-Y4(-1)*Y4(1))-sum(c*v**i for i,c in c4.items()))==0
h=s.symbols('h',nonnegative=True)
# Each minimum below follows from concavity of a quadratic on [0,1].
endpoints=[A6,A5,A4,A3,C6,C6+B6-A6,C5,C5+B5-A5,D4,D4+C4,D4+C4-B4-A4,C3,C3-B3-A3,(k-4)*(k-1)]
assert all(all(c>=0 for c in s.Poly(s.expand(e.subs(k,h+4)),h).all_coeffs()) for e in endpoints)
json.dump({'hooks_3_and_4':checks,'symbolic_determinants':2,'positive_endpoint_polynomials':len(endpoints)},open('proof_checks_summary.json','w'))
print('PASS',checks,'hook rows; two exact symbolic determinant identities;',len(endpoints),'endpoint polynomial certificates')
# Correct labels on an exploratory geometric-input probe: it was not a counterexample.
p=Path('more_checks.py');t=p.read_text().replace('A finite geometric input refutes ordinary LC preservation by T3.','A finite geometric input probes ordinary LC preservation by T3.').replace('T3 LC-input counterexample','T3 geometric-input probe').replace('T3_input_counterexample','T3_geometric_input_probe');p.write_text(t)
