"""Consequences of Theorem 7.1 for nu(a,3): compare the known row function F_3 (ANS-119 (16)) with the
project table and with the falling-chain counts of the type certificate (a <= 32); check the sign rule
(-1)^a nu(a,3) >= 0 that CL-shellability forces, as far as the series is expanded."""
import csv, re
N = 400
num = [0, -1, -1, 0, -1, -2, 1, 6, 4, 0, -3, -2]
def mul(p, q):
    r = [0]*min(N, len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x == 0 or i >= N: continue
        for j, y in enumerate(q):
            if i+j >= N: break
            r[i+j] += x*y
    return r
den = [1]
for f in [[1, 1]]*3 + [[1, 0, 0, -1], [1, 0, 0, 3, 0, 0, -1, 0, 0, -1]]: den = mul(den, f)
# series division num/den
c = [0]*N
for n in range(N):
    v = (num[n] if n < len(num) else 0) - sum(den[k]*c[n-k] for k in range(1, min(n, len(den)-1)+1))
    c[n] = v // den[0]
tab = {}
for r in csv.DictReader(open('/dev/stdin')):
    if r['b'] == '3': tab[int(r['a'])] = int(r['nu'])
agree = all(c[a] == v for a, v in tab.items() if a < N); print('table entries beyond N:', sum(1 for a in tab if a >= N))
print('table range a =', min(tab), '..', max(tab), '| F_3 series agrees with table:', agree)
fall = {}
for fn in ['tcert_verify_1_24.log', 'tcert_verify_25_32.log']:
    for line in open(fn):
        m = re.match(r'a (\d+) certificate OK.*falling chains (\d+)', line)
        if m: fall[int(m[1])] = int(m[2])
print('falling chains = (-1)^a nu(a,3) for a = 1..32:', all(fall[a] == (-1)**a * c[a] for a in range(1, 33)))
bad = [a for a in range(1, N) if (-1)**a * c[a] <= 0]
print('(-1)^a nu(a,3) > 0 for 1 <= a <', N, ':', not bad, bad[:5])
print('ratio |nu(a+1)/nu(a)| at a = 399:', abs(c[399]/c[398]), ' (cube-root rate 1.475807428...)', 'a=0 value', c[0])
import math
for a in (100, 200, 399):
    print('a', a, '|nu|^(1/a) =', round(math.exp(math.log(abs(c[a]))/a), 6), ' ratio over 3 steps ^(1/3) =', round(abs(c[a]/c[a-3])**(1/3), 9))
