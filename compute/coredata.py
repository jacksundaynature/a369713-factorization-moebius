# c_nu(m) = mu(nu + 1^m, (|nu|+m)) for all cores nu (parts >= 2), |nu| <= N, |nu|+m <= K, via nrowg2 (exact).
import subprocess, sys, json
N=int(sys.argv[1]); K=int(sys.argv[2])
def cores(n,mx):
    if n==0: yield (); return
    for p in range(min(n,mx),1,-1):
        for r in cores(n-p,p): yield (p,)+r
out={}
for n in range(2,N+1):
    for nu in cores(n,n):
        r=subprocess.run(['./nrowg2',','.join(map(str,nu)),str(K)],capture_output=True,text=True).stdout.split('\n')
        out[','.join(map(str,nu))]={int(l.split()[0]):int(l.split()[1]) for l in r if l.strip()}
        print(nu,len(out[','.join(map(str,nu))]),file=sys.stderr,flush=True)
json.dump(out,open(f'coredata_{N}_{K}.json','w'))
