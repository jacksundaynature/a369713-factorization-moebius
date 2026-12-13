"""Exact certificate for the wrong top-homology Euler sign for a >= 19."""
import json
import sympy as s
from fractions import Fraction as F

x=s.symbols('x')
p=[0,1,0,-4,-1,-2,1,29,10,-54,-10,29,-21,71,24,-180,-53,312,60,-358,140,56,-165,211,83,-395,-205,494,21,-194,41,-92,103,189,87,-202,-86,76,10,33,-50,-41,-13,27,32,-5,-3,-6,0,2,1,0,-1]
J=1-5*x-16*x**2+7*x**3+17*x**4-8*x**5-2*x**6+x**7
B=(1-x)*(1+x)**4*(1+x**4)*(1-x*x-x**4)**2*(1-3*x**4-x**8+x**12)
Q=s.Poly(B*J.subs(x,x**4),x)
P=sum(c*x**i for i,c in enumerate(p))
A=s.rem(P*s.invert(B,J.subs(x,x**4),x),J.subs(x,x**4),x)
assert s.rem(P-B*A,J.subs(x,x**4),x)==0


def interval_mul(a,b):
    vals=[u*v for u in a for v in b]
    return min(vals),max(vals)


def poly_interval(poly,a,b):
    out=(F(0),F(0))
    for c in s.Poly(poly,x).all_coeffs():
        out=interval_mul(out,(a,b))
        c=F(int(s.numer(c)),int(s.denom(c)))
        out=(out[0]+c,out[1]+c)
    return out


def eval_rat(poly,z):
    return poly_interval(poly,z,z)[0]


root_intervals=[
    (F(-2693,1000),F(-2692,1000)),
    (F(-798,1000),F(-797,1000)),
    (F(-483,1000),F(-482,1000)),
    (F(141312132607,10**12),F(141312132608,10**12)),
    (F(1431,1000),F(1433,1000)),
    (F(1937,1000),F(1938,1000)),
    (F(2461,1000),F(2463,1000))]
endpoint_signs=[]
for l,h in root_intervals:
    jl,jh=eval_rat(J,l),eval_rat(J,h)
    assert jl*jh<0
    endpoint_signs.append([1 if jl>0 else -1,1 if jh>0 else -1])
# Seven disjoint sign-changing intervals exhaust the roots of this degree-7 polynomial.
rl,rh=root_intervals[3]
assert rh<F(1,7)
R=F(2,3)
t=R**4
assert rh<t<min(min(abs(l),abs(h)) for i,(l,h) in enumerate(root_intervals) if i!=3)
J_lower=F(1)
for l,h in root_intervals:
    if h<0:
        l,h=-h,-l
    distance=l-t if l>t else t-h
    assert distance>0
    J_lower*=distance
numerator_bound=sum(abs(c)*R**i for i,c in enumerate(p))
denominator_bound=(1-R)**5*(1-R**4)*(1-R**2-R**4)**2*(1-3*R**4-R**8-R**12)*J_lower
assert denominator_bound>0
M=numerator_bound/denominator_bound
assert M<10**8

# H(y)=F_4(-y). Its four dominant residues grouped by a mod 4 are positive.
den=poly_interval(-x*s.diff(J,x),rl,rh)
assert den[0]>0
residues=[]
simple_bounds=[(F(2649,10000),F(2650,10000)),(F(4630,10000),F(4631,10000)),
               (F(7342,10000),F(7343,10000)),(F(12704,10000),F(12706,10000))]
for r in range(4):
    ar=sum(A.coeff(x,i)*x**((i-r)//4) for i in range(r,28,4))
    norm=(-1)**r*ar
    iv=poly_interval(norm,rl,rh)
    c=(iv[0]/den[1],iv[1]/den[0])
    assert c[0]>F(1,10)
    assert simple_bounds[r][0]<c[0]<=c[1]<simple_bounds[r][1]
    residues.append(dict(r=r,scaled_A_coefficients=[int(s.expand(ar*2030625).coeff(x,i)) for i in range(7)],
                         amplitude_bounds=[str(v) for v in c]))

# The pole contribution exceeds the Cauchy-circle remainder for k>=100.
assert F(1,10)*R**3*(F(112,81)**100)>10**8

# All smaller a in the claimed range are certified by the exact recurrence.
q=list(map(int,reversed(Q.all_coeffs())))
values=[]
for n in range(400):
    values.append((p[n] if n<len(p) else 0)-sum(q[j]*values[n-j] for j in range(1,min(n,len(q)-1)+1)))
assert all((-1)**a*values[a]>0 for a in range(19,400))
assert all((-1)**a*values[a]<0 for a in range(4,19))
result=dict(P=p,Q=q,root_intervals=[[str(a),str(b)] for a,b in root_intervals],endpoint_signs=endpoint_signs,
            residues=residues,M_bound=str(M),M_less_than=10**8,amplitude_lower_bound='1/10',
            asymptotic_k_threshold=100,finite_a_range=[19,399],first_values={a:values[a] for a in range(16,25)})
with open('row4_sign_certificate185.json','w') as f:json.dump(result,f,indent=2)
print(json.dumps(dict(first_values=result['first_values'],M_float=float(M),
                     amplitude_enclosures=[[float(F(v)) for v in z['amplitude_bounds']] for z in residues],
                     scaled_A_coefficients=[z['scaled_A_coefficients'] for z in residues]),indent=2))
