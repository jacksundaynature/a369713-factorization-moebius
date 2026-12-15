import time, json, math, sys
from partitions import partitions
import brute, core
N = int(sys.argv[1])
bad = 0
for n in range(2, N+1):
    for lam in partitions(n):
        t=time.time(); b, size = brute.total_mu(lam); tb=time.time()-t
        t=time.time(); c = core.total_mu(lam); tc=time.time()-t
        extra = ''
        if 1 in lam:
            pred = (-1)**(n-1) * math.factorial(n-1) // math.prod(math.factorial(x) for x in lam if x>1)
            # formula (n-1)!/prod lambda_i! (all parts, parts 1 contribute 1)
            extra = 'simple-formula-ok' if pred == b else 'SIMPLE-FORMULA-FAIL %d'%pred
        if b != c: bad += 1
        print(n, lam, b, c, 'OK' if b==c else 'MISMATCH', size, extra, '%.1f %.1f'%(tb,tc), flush=True)
print('mismatches', bad)
