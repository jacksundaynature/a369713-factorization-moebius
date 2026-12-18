"""Check the 12-row table of ANS-276 Theorem 1 (local maps): order isomorphism for packing,
restrictions for k=3,4 and eps=0,1, bridge equivariance.  Usage: python3 check_local.py"""
from collections import Counter
from ref276 import key, all_subms, multiset_partitions


def pack(f, targets):
    """can the members of family f be distributed over targets (list of multisets)?"""
    caps = [Counter(t) for t in targets]
    f = sorted(f, key=len, reverse=True)

    def rec(i):
        if i == len(f):
            return True
        a = Counter(f[i])
        for c in caps:
            if all(c[x] >= n for x, n in a.items()):
                c.subtract(a)
                if rec(i + 1):
                    c.update(a)
                    return True
                c.update(a)
        return False
    return rec(0)


def below(H):
    """all families of groups (>=2 elements) packing into the multiset of groups H"""
    out = set()
    # families packing into H = union over choices of a family inside each member of H
    per = []
    for E in H:
        fs = set()
        for S in set(all_subms(E)):
            for p in multiset_partitions(S):
                if all(len(g) >= 2 for g in p):
                    fs.add(p)
        per.append(fs)
    from itertools import product
    for combo in product(*per):
        fam = []
        for f in combo:
            fam += list(f)
        out.add(key(fam))
    return out


u, v = 'u', 'v'
a = key((u, u)); b = key((u,) * 3); c = key((u,) * 4)
d = key((u, u, v)); e = key((u, u, u, v)); f = key((u,) * 4 + (v,)); s = key((u, v))
F = lambda *gs: key(gs)
table = {
    F(): F(), F(a): F(a), F(s): F(s), F(b): F(a, a), F(d): F(d), F(a, a): F(b),
    F(a, s): F(a, s), F(c): F(a, b), F(e): F(a, d), F(b, s): F(a, a, s), F(a, d): F(e), F(f): F(a, e),
}
ok = True
for k in (3, 4):
    for eps in (0, 1):
        G = key((u,) * k + ((v,) if eps else ()))
        H2 = [a, key((u,) * (k - 1) + ((v,) if eps else ()))]
        src = below([G])
        tgt = below(H2)
        dom = {z for z in src}
        mp = {z: table[z] for z in dom}
        bij = set(mp.values()) == tgt and len(set(mp.values())) == len(dom)
        order = all(pack(z1, z2) == pack(mp[z1], mp[z2]) for z1 in dom for z2 in dom)
        br = all(mp[key(z + (s,))] == key(mp[z] + (s,)) for z in dom if key(z + (s,)) in dom)
        brp = all((s in z) == (s in mp[z]) for z in dom)
        print(f"k={k} eps={eps} |src|={len(src)} |tgt|={len(tgt)} bijection={bij} "
              f"order_iso={order} bridge_equiv={br} bridge_presence={brp} pairs={len(dom)**2}")
        ok &= bij and order and br and brp
print("ALL OK" if ok else "FAILURE")
