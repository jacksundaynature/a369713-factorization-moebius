import sympy as s
from math import comb
h,k,u,z,w,v=s.symbols('h k u z w v')
x={-5:u*u/v**2,-4:u/v,-3:1,-2:v,-1:z*v*v,0:z*z*w*v**3,1:z**3*w*w*v**4}
def Y(d):
 j=k+d
 return x[d-4]+(j-2)*x[d-3]+(1+j*(j-1)/2)*x[d-2]+j*(j+1)*(j+2)/6*x[d-1]+j*(j+1)*(j+2)*(j+3)/24*x[d]
p=s.Poly(s.expand(576*v*v*(Y(0)**2-Y(-1)*Y(1))).subs(k,h+4),v)
for (ev,),coef in p.terms():
 pp=s.Poly(coef,u,z,w);du,dz,dw=pp.degree(u),pp.degree(z),pp.degree(w);bad=[]
 for i in range(du+1):
  for j in range(dz+1):
   for q in range(dw+1):
    b=s.expand(sum(c*s.Rational(comb(i,a),comb(du,a))*s.Rational(comb(j,b),comb(dz,b))*s.Rational(comb(q,d),comb(dw,d)) for (a,b,d),c in pp.terms() if a<=i and b<=j and d<=q))
    if any(c<0 for c in s.Poly(b,h).all_coeffs()):bad.append((i,j,q,s.factor(b)))
 print(ev,du,dz,dw,'bad:',bad)
