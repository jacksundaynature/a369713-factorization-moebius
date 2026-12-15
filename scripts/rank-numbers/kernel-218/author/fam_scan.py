import sys, json, time
from burnside import rank_row_burnside
def unimodal(w):
    w = [x for x in w[1:]]
    i = 0
    while i+1 < len(w) and w[i+1] >= w[i]: i += 1
    while i+1 < len(w) and w[i+1] <= w[i]: i += 1
    return i == len(w)-1
def lc_fails(w):
    w = w[1:]
    return [k+1 for k in range(1, len(w)-1) if w[k]**2 < w[k-1]*w[k+1]]
fam = sys.argv[1]; out = open(sys.argv[2], 'a')
shapes = []
if fam == "3m": shapes = [(3,)*m for m in range(1, 61)]
if fam == "4m": shapes = [(4,)*m for m in range(1, 31)]
if fam == "5m": shapes = [(5,)*m for m in range(1, 21)]
if fam == "3m1j": shapes = [(3,)*m + (1,)*j for m in range(1, 16) for j in range(1, 16)]
if fam == "3m2l": shapes = [(3,)*m + (2,)*l for m in range(1, 16) for l in range(1, 16)]
if fam == "4m1j": shapes = [(4,)*m + (1,)*j for m in range(1, 11) for j in range(1, 16)]
if fam == "3mbig": shapes = [(3,)*m for m in range(61, 91)]
if fam == "4mbig": shapes = [(4,)*m for m in range(31, 46)]
if fam == "6m": shapes = [(6,)*m for m in range(1, 16)]
if fam.startswith("le3mass"):
    lo, hi = map(int, fam[7:].split("-"))
    shapes = [(3,)*m + (2,)*l + (1,)*j for n in range(lo, hi+1) for m in range(n//3+1) for l in range((n-3*m)//2+1) for j in [n-3*m-2*l] if m > 0 or l > 0]
t0 = time.time()
for lam in shapes:
    t = time.time(); w = rank_row_burnside(lam)
    rec = {"shape": lam, "n": sum(lam), "unimodal": unimodal(w), "lc_fail": lc_fails(w), "sec": round(time.time()-t, 2)}
    out.write(json.dumps(rec)+"\n"); out.flush()
    if not rec["unimodal"] or rec["lc_fail"]: print("NOTE", rec, flush=True)
    if time.time() - t0 > 840: print("time cap at", lam, flush=True); break
print("done", fam, round(time.time()-t0,1), flush=True)
