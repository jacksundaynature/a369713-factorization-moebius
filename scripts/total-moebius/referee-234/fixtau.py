"""mu of the tau-fixed subposet of V_(3,1,1,2^(m-1)), tau swapping the two simple colours (coords 1,2)."""
from mob import vp, downset, M
from Echeck import E_B
def sw(P):
    return tuple(sorted(((v[0], v[2], v[1]) + v[3:] for v in P), reverse=True))
for m in range(1, 4):
    lam = (3, 1, 1) + (2,) * (m - 1)
    fixed = [P for P in vp(lam) if sw(P) == P]
    fs = set(fixed)
    fixed.sort(key=lambda e: -len(e))
    mu = {}
    for s in fixed:
        if len(s) == sum(lam): mu[s] = 1; continue
        mu[s] = -sum(mu[p] for p in downset(s) if p != s and p in fs)
    muf = mu[(lam,)]
    full = M(lam)
    print(m, "M(3,1,1,2^%d)=%d" % (m - 1, full), "mu(Fix)=", muf, "avg=", (full + muf) / 2,
          "E(3,2^m)=", E_B((3,) + (2,) * m), "M(3,2^m)=", M((3,) + (2,) * m))
