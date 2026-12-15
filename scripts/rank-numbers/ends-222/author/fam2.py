"""LC/unimodality of families with doubled colours, exact (slot-Burnside engine of REQ-218)."""
import sys, json, time
sys.path.insert(0, '../REQ-218')
from burnside import rank_row_burnside
def unimodal(w):
    w = list(w[1:]); i = 0
    while i+1 < len(w) and w[i+1] >= w[i]: i += 1
    while i+1 < len(w) and w[i+1] <= w[i]: i += 1
    return i == len(w)-1
def lc_fails(w):
    w = w[1:]
    return [k+1 for k in range(1, len(w)-1) if w[k]**2 < w[k-1]*w[k+1]]
fam = sys.argv[1]; out = open(sys.argv[2], 'a'); t0 = time.time()
if fam == "a2l": shapes = [(a,) + (2,)*l for a in range(3, 13) for l in range(1, 13)]
if fam == "ab2l": shapes = [(a, b) + (2,)*l for a in range(4, 9) for b in range(4, a+1) for l in range(1, 9)]
if fam == "a2l1j": shapes = [(a,) + (2,)*l + (1,)*j for a in range(4, 9) for l in range(1, 7) for j in range(1, 7)]
if fam == "ab1j": shapes = [(a, b) + (1,)*j for a in range(4, 11) for b in range(4, a+1) for j in range(1, 9)]
if fam == "a2lbig": shapes = [(a,) + (2,)*l for a in range(3, 21) for l in range(1, 26) if not (a <= 12 and l <= 12)]
if fam == "ab2lbig": shapes = [(a, b) + (2,)*l for a in range(4, 15) for b in range(4, a+1) for l in range(1, 16) if not (a <= 8 and l <= 8)]
if fam == "ab1jbig": shapes = [(a, b) + (1,)*j for a in range(4, 21) for b in range(4, a+1) for j in range(1, 16) if not (a <= 10 and j <= 8)]
if fam == "a3l": shapes = [(a,) + (3,)*l for a in range(4, 16) for l in range(1, 16)]
for lam in shapes:
    t = time.time(); w = rank_row_burnside(lam)
    rec = {"shape": lam, "n": sum(lam), "unimodal": unimodal(w), "lc_fail": lc_fails(w), "sec": round(time.time()-t, 2)}
    out.write(json.dumps(rec) + "\n"); out.flush()
    if not rec["unimodal"] or rec["lc_fail"]: print("NOTE", rec, flush=True)
    if time.time() - t0 > 850: print("time cap at", lam, flush=True); break
print("done", fam, round(time.time()-t0, 1), flush=True)
