exec(open("checks2.py").read().split("r3_ok = r3_bad")[0])
nt = 0; ok = 0
for x in allx:
    nc = len(x[0]); ext = [tuple(b) + (0,) for b in x]
    for ti in range(len(ext)):
        T = ext[ti]; R = ext[:ti] + ext[ti + 1:]
        if not R: continue
        for u in range(nc + 1):
            for v in range(u + 1, nc + 1):
                sT = swapcol(T, u, v)
                if sT == T: continue
                MR = M_of(R); S = M_of([T]) & MR; S2 = M_of([sT]) & MR
                if S == S2 and all(swapcol(s, u, v) == s for s in S):
                    y = canon(R + [sT])
                    if y != x:
                        nt += 1; ok += isomorphic(g_of(x), g_of(y))
print("R3 applications with y != x up to color perm:", nt, "iso:", ok)
