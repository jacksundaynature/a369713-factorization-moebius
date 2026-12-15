import sys, time, json, core
c = tuple(int(x) for x in sys.argv[1].split(','))
A = int(sys.argv[2]); out = open(sys.argv[3], 'a'); tlim = float(sys.argv[4]) if len(sys.argv)>4 else 1500
S = core.Solver(len(c)+1); t0=time.time()
for a in range(0, A+1):
    lam = c + (a,)
    t = time.time()
    M = core.total_mu(lam) if sum(lam) <= 2 or sum(1 for x in lam if x) == 1 else S.W((lam,))
    rec = {"row": c, "a": a, "M": M, "sec": round(time.time()-t, 2)}
    out.write(json.dumps(rec)+"\n"); out.flush()
    if time.time()-t0 > tlim: break
