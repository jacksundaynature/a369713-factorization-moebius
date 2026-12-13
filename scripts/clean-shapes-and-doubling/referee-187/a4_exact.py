"""Independent rational checks of the printed source fourth row; no old code imported."""
import json
from fractions import Fraction as F
import sympy as s
x=s.Symbol('x'); z=s.Symbol('z')
p=[0,1,0,-4,-1,-2,1,29,10,-54,-10,29,-21,71,24,-180,-53,312,60,-358,140,56,-165,211,83,-395,-205,494,21,-194,41,-92,103,189,87,-202,-86,76,10,33,-50,-41,-13,27,32,-5,-3,-6,0,2,1,0,-1]
j=[1,-5,-16,7,17,-8,-2,1]
P=sum(v*x**i for i,v in enumerate(p)); J=sum(v*z**i for i,v in enumerate(j)); J4=J.subs(z,x**4)
B=(1-x)*(1+x)**4*(1+x**4)*(1-x*x-x**4)**2*(1-3*x**4-x**8+x**12)
Q=s.Poly(B*J4,x); qs=list(reversed(Q.all_coeffs()))
nu=[]
for a in range(1001): nu.append(int((p[a] if a<len(p) else 0)-sum(qs[i]*nu[a-i] for i in range(1,min(a,57)+1))))
assert all((-1)**a*nu[a]>0 for a in range(19,1001))
A=s.rem(P*s.invert(B,J4,x),J4,x)
assert s.rem(A*B-P,J4,x)==0
assert s.gcd(P,Q.as_expr())==1
intervals=[(F('-2.693'),F('-2.692')),(F('-.798'),F('-.797')),(F('-.483'),F('-.482')),(F(141312132607,10**12),F(141312132608,10**12)),(F('1.431'),F('1.433')),(F('1.937'),F('1.938')),(F('2.461'),F('2.463'))]
def horner(cs,t):
 v=F(0)
 for c in reversed(cs): v=v*t+c
 return v
def mul(u,v):
 w=[a*b for a in u for b in v]; return min(w),max(w)
def padd(u,v): return u[0]+v[0],u[1]+v[1]
def inv(u):
 assert u[0]*u[1]>0
 return 1/u[1],1/u[0]
def ihorner(cs,t):
 v=(F(0),F(0))
 for c in reversed(cs): v=padd(mul(v,t),(c,c))
 return v
assert all(horner(j,l)*horner(j,r)<0 for l,r in intervals)
rho=intervals[3]
assert rho[1]<F(1,7)
Ac=[F(A.expand().coeff(x,i)) for i in range(28)]
amplitudes=[]
limits=[(F('.2649'),F('.2650')),(F('.4630'),F('.4631')),(F('.7342'),F('.7343')),(F('1.2704'),F('1.2706'))]
for r in range(4):
 ar=Ac[r::4]
 cr=mul(ihorner([(-1)**(r+1)*v for v in ar],rho),inv(mul(rho,ihorner([i*j[i] for i in range(1,8)],rho))))
 assert limits[r][0]<cr[0]<=cr[1]<limits[r][1]
 amplitudes.append([str(t) for t in cr])
R=F(2,3); t=R**4
# J is monic. Distance from |y^4|=R^4 to each real-root interval.
dists=[]
for l,r in intervals:
 abslo=F(0) if l<=0<=r else min(abs(l),abs(r))
 abshi=max(abs(l),abs(r))
 dist=max(abslo-t,t-abshi)
 assert dist>0
 dists.append(dist)
Jlower=F(1)
for dist in dists:Jlower*=dist
Blower=(1-R)**5*(1-R**4)*(1-R**2-R**4)**2*(1-3*R**4-R**8-R**12)
assert Blower>0
bound=sum(abs(v)*R**i for i,v in enumerate(p))/(Blower*Jlower)
assert bound<10**8
threshold=F(1,10)*R**3*F(112,81)**100
assert threshold>10**8
C=(x-1)**4*(x+1)*(x**4+1)**2*(x*x-x+1)*(x**4+x*x-1)**2*(x**9-x**6-3*x**3+1)*(x**12-x**8-3*x**4+1)*J4
quot,rem=s.div(C,Q.as_expr().subs(x,-x),x)
assert rem==0
out={'degrees':[s.degree(P,x),s.degree(Q.as_expr(),x)],'gcd':1,'nu_0_24':nu[:25], 'finite_signs':'19..1000 inclusive','root_sign_changes':7,'A_ascending':[str(t) for t in Ac],'amplitudes':amplitudes,'contour_upper_bound':str(bound),'contour_upper_float':float(bound),'threshold_lower_float':float(threshold),'C_degree':s.degree(C,x),'cleared_numerator_degree':s.degree(quot*P.subs(x,-x),x)}
open('a4_exact.json','w').write(json.dumps(out,indent=2,default=int)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['A_ascending','amplitudes','contour_upper_bound']},indent=2,default=int))
