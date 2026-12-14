exec(open('transform3.py').read().split('p=s.Poly')[0])
U,Z=s.symbols('U Z')
expr=s.cancel(36*v*v*(Y(0)**2-Y(-1)*Y(1))).subs({u:U*(k-2)/(k-1),z:Z*(k-1)/k})
expr=s.Poly(s.expand(s.cancel(expr*k**2*(k-1)**2)).subs(k,h+3),v)
cert={}
for (ev,),coef in expr.terms():
 pp=s.Poly(coef,U,Z);du=pp.degree(U);dz=pp.degree(Z);bad=[];bs=[]
 for i in range(du+1):
  for j in range(dz+1):
   b=s.expand(sum(c*s.Rational(comb(i,a),comb(du,a))*s.Rational(comb(j,b),comb(dz,b)) for (a,b),c in pp.terms() if a<=i and b<=j))
   bs.append((i,j,str(s.factor(b))))
   if any(c<0 for c in s.Poly(b,h).all_coeffs()):bad.append((i,j,s.factor(b)))
 cert[ev]={'degrees':(du,dz),'bernstein':bs};print(ev,'bad:',bad)
import json
json.dump(cert,open('transform3_certificate.json','w'),indent=2)
