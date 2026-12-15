"""Test the 'centre-outward partial sum' (Abel summation) sufficient criterion
for a kernel K(k,r), r>=1, to preserve log-concavity of interval-supported inputs."""
import sys
from core import kernel_poly_coeffs

def check(K, b, kmax, verbose=False):
    fails = []
    for k in range(2, kmax+1):
        rs = range(max(1, k-b-1), k+2)
        C = {}
        for r in rs:
            for s in rs:
                if r > s: continue
                B1 = K(k,r)*K(k,s) - K(k-1,r)*K(k+1,s)
                if r == s:
                    C[(r,s)] = B1
                else:
                    C[(r,s)] = B1 + K(k,s)*K(k,r) - K(k-1,s)*K(k+1,r)
        ms = sorted(set(r+s for (r,s) in C))
        for m in ms:
            pairs = sorted([(r,s) for (r,s) in C if r+s == m], key=lambda p: -p[0])  # centre first
            tot = 0
            for (r,s) in pairs:
                tot += C[(r,s)]
                if tot < 0:
                    fails.append((k, m, r, s, tot))
                    break
    return fails

if __name__ == "__main__":
    import ast
    beta = ast.literal_eval(sys.argv[1])
    kmax = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    K = kernel_poly_coeffs(beta)
    f = check(K, sum(beta), kmax)
    print(beta, "fails:", len(f), f[:10])
