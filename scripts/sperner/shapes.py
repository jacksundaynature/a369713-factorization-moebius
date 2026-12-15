import sys
def parts(n, mx=None):
    if mx is None: mx = n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for p in parts(n-k, k): yield [k]+p
if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    print(" ".join(",".join(map(str,p)) for n in range(lo,hi+1) for p in parts(n)))
