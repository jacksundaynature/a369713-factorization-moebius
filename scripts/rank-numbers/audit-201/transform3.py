import sympy as s
from math import comb
h,k,u,z,v=s.symbols('h k u z v')
x={-4:u*u/v**2,-3:u/v,-2:1,-1:v,0:z*v*v,1:z*z*v**3}
def Y(d):
 j=k+d
 return x[d-3]+(j-1)*x[d-2]+(j*(j+1)/2)*x[d-1]+j*(j+1)*(j+2)/6*x[d]
p=s.Poly(s.expand(36*v*v*(Y(0)**2-Y(-1)*Y(1))).subs(k,h+3),v)
# Convert power basis to a Bernstein basis of degree (du,dz), with unnormalised basis binom(d,i)u^i(1-u)^(d-i).
for (ev,),coef in p.terms():
 pp=s.Poly(coef,u,z);du=pp.degree(u);dz=pp.degree(z)
 bad=[]
 for i in range(du+1):
  for j in range(dz+1):
   b=s.expand(sum(c*s.Rational(comb(i,a),comb(du,a))*s.Rational(comb(j,b),comb(dz,b)) for (a,b),c in pp.terms() if a<=i and b<=j))
   if any(c<0 for c in s.Poly(b,h).all_coeffs()):bad.append((i,j,s.factor(b)))
 print('v exponent',ev,'degrees',du,dz,'negative',bad)
print('geometric:',s.factor(p.as_expr().subs({u:1,z:1})))
