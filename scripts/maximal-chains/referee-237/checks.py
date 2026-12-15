import json
from fractions import Fraction as F
from math import factorial as fa, comb
from scripts import scripts, T, M
C = {tuple(json.loads(l)['lam']): json.loads(l)['C'] for l in open('mergeC.jsonl')}
for l in open('def_le8.jsonl'):
    d = json.loads(l); C.setdefault(tuple(d['lam']), d['C']); assert C[tuple(d['lam'])] == d['C']
O = {tuple(json.loads(l)['lam']): json.loads(l)['O'] for l in open('orb_le9.jsonl')}
print('== T2')
for n in range(3, 12):
    lam = (2,)+(1,)*(n-2)
    if lam in C: print(n, 'C(2,1^)', C[lam] == F(fa(n)*fa(n-2)*(3*n-1), 3*2**n), end='; ')
    lam = (3,)+(1,)*(n-3)
    if lam in C: print('C(3,1^)', C[lam] == F(fa(n)*fa(n-2)*(n+1), 3*2**n), 'A085356 form', C[lam]==F(M(n+1),3*n*(n-1)))
print('F_n recursion/closed form:')
Fn = {2: 1}
for n in range(3, 15):
    Fn[n] = M(n-1) + comb(n-2, 2)*Fn[n-1]
print(all(Fn[n] == F(fa(n)*fa(n-2), 3*2**(n-2)) for n in range(2, 15)))
print('== T3 O-C (O by Burnside, C by merges/definition)')
for lam in sorted(O, key=sum):
    lp = tuple(a for a in lam if a > 1); j = len(lam)-len(lp)
    if lp in [(4,), (2,2), (5,), (3,2)] and lam in C:
        n = sum(lam)
        print(lam, O[lam]-C[lam], O[lam]-C[lam] == F(fa(n)*fa(n-3), 15*2**(n-1)))
print('== T1 / Q checks via script decomposition vs merge C')
for lp in [(2,), (3,), (4,), (2,2), (5,), (3,2)]:
    S = scripts(lp); k = sum(lp)
    ok = []
    for j in range(1, 12-k+1):
        lam = lp + (1,)*j
        if lam in C: ok.append(C[lam] == M(j)*sum(T(w, j) for w, _ in S))
    print(lp, 'script-sum == mergeC for j=1..', len(ok), all(ok))
# Q explicit forms from report
Qs = {(2,): [1, F(5,3)], (3,): [1, 5, 4], (4,): [1, 10, F(341,15), F(214,15)], (2,2): [1, F(22,3), F(683,45), F(406,45)]}
for lp, co in Qs.items():
    k = sum(lp); pr = 1
    for a in lp: pr *= fa(a)
    S = scripts(lp); good = True
    for j in range(1, 30):
        q = sum(c*j**(len(co)-1-i) for i, c in enumerate(co))
        den = 1
        for t in range(1, k): den *= (j+t)
        Cj = M(j)*sum(T(w, j) for w, _ in S)
        good &= (Cj == M(j+k)*q/(pr*den))
    S2 = sum(comb(a, 2) for a in lp)
    print(lp, 'Q formula j=1..29', good, '; j^{k-2} coeff', co[1], '== K2+2/3 S2', co[1] == comb(k,2)+F(2,3)*S2)
print('== P(3) formula', all(sum(T(w,j) for w,_ in scripts((3,))) == F(j*(j+1)**2*(j+2)*(j+3)*(j+4),48) for j in range(1,20)))
print('== P(2) formula', all(sum(T(w,j) for w,_ in scripts((2,))) == F(j*(j+1)*(j+2)*(3*j+5),24) for j in range(1,20)))
print('== T_mmaa', all(T('mmaa',j) == F((j+4)*(j+3)*(j+2)*(j+1)**2*j,240) for j in range(1,40)))
# rational forms of section 4.2
for lp, num, den45 in [((4,), lambda n: 15*n**3-30*n**2-139*n+290, 15), ((2,2), lambda n: 45*n**3-210*n**2+203*n+74, 45)]:
    pr = 24 if lp == (4,) else 4
    S = scripts(lp); ok = True
    for n in range(5, 30):
        j = n-4
        ok &= M(j)*sum(T(w,j) for w,_ in S) == F(M(n), pr)*F(num(n), den45*(n-1)*(n-2)*(n-3))
    print('sec4.2 rational form', lp, ok)
print('== T4 numeric: (C prod/M_n - 1)*n vs 2/3 S2, using script sums up to n=200')
for lp in [(2,), (4,), (2,2), (3,2)]:
    S = scripts(lp); k = sum(lp); pr = 1
    for a in lp: pr *= fa(a)
    S2 = sum(comb(a,2) for a in lp)
    row = []
    for n in [10, 50, 200]:
        j = n-k
        Cn = M(j)*sum(T(w,j) for w,_ in S)
        row.append(round(float((F(Cn*pr, M(n)) - 1)*n), 4))
    print(lp, row, 'target', float(F(2,3)*S2))
