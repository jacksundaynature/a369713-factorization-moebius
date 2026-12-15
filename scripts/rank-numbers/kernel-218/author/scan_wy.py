import sys, time
from core import kernel_poly_coeffs
from wy import check
def partitions(n, maxp=None):
    if maxp is None: maxp = n
    if n == 0:
        yield (); return
    for p in range(min(n, maxp), 0, -1):
        for rest in partitions(n-p, p):
            yield (p,) + rest
if __name__ == "__main__":
    N = int(sys.argv[1]); kmax = int(sys.argv[2])
    t=time.time(); bad=[]; cnt=0
    for n in range(1, N+1):
        for beta in partitions(n):
            K = kernel_poly_coeffs(beta)
            f = check(K, n, kmax)
            cnt += 1
            if f: bad.append((beta, f[:3])); print("FAIL", beta, f[:3], flush=True)
    print("checked", cnt, "bad", len(bad), "time", time.time()-t)
