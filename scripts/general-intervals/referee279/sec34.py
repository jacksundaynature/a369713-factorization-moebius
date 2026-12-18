from ref279 import *
def type_G(g, u, v, k, eps):
    return msub(g, [u]*k + [v]*eps) and Counter(g)[u] >= 2
def separated(P, u, v, k, eps):
    G = ms([u]*k + [v]*eps); b = sum(G)
    c1 = all(G in R and all(Counter(c)[u] <= 1 for c in R if c != G) or
             (Counter(R)[G] >= 1 and all(Counter(c)[u] <= 1 for c in (list(R)[:]) if c != G)) for R in P.R)
    c1 = all(G in R and all(Counter(c)[u] <= 1 for c in mminus_list(R, [G])) for R in P.R)
    def c2for(Q):
        TG = [g for g in Q.M if type_G(g, u, v, k, eps)]
        oth = {sum(g) for g in Q.M if not type_G(g, u, v, k, eps)}
        return all(sum(g) not in oth for g in TG)
    c2 = c2for(P)
    Wp = ms(list(P.W) + [u]); yp = list(P.y); yp.remove(b); yp = ms(yp + [2*u, b-u])
    Q = Pair(Wp, yp)
    A = ms([u, u]); B = ms([u]*(k-1) + [v]*eps)
    c3 = all(A in R and B in R and all(Counter(c)[u] <= 1 for c in mminus_list(R, [A, B])) for R in Q.R) and c2for(Q)
    return c1, c2, c3, Q
def mminus_list(R, rem):
    R = list(R)
    for x in rem: R.remove(x)
    return R
def vi(P): return all(len(v) == 1 for v in P.fibres().values())
for k in (3, 4):
    for eps in (0, 1):
        W = [1]*k + [10]*eps + [100, 101, 101, 101, 102]; y = [k + 10*eps, 202, 303]
        P = Pair(W, y)
        c1, c2, c3, Q = separated(P, 1, 10, k, eps)
        E, cov = interval(P.W, P.y); E2, cov2 = interval(Q.W, Q.y)
        print(f"k={k} eps={eps}: rank={len(P.W)-len(P.y)} sumfree={P.sumfree()} reduced={P.reduced()} rho={len(P.R)} "
              f"C1={c1} C2={c2} C3={c3} VI={vi(P)} target VI={vi(Q)} |[P]|={len(E)} |[Q]|={len(E2)} iso={isomorphic(Poset(E,cov),Poset(E2,cov2))}")
P = Pair((1,1,1,4,5,5,5,6), (3,10,15))
c1, c2, c3, Q = separated(P, 1, None, 3, 0)
EP, cP = interval(P.W, P.y); EQ, cQ = interval(Q.W, Q.y)
pp, pq = Poset(EP, cP), Poset(EQ, cQ)
P0 = Pair((4,5,5,5,6), (10,15)); E0, c0 = interval(P0.W, P0.y); p0 = Poset(E0, c0)
print("3.5 P:", P.Rbig, "Q:", Q.W, Q.y, Q.Rbig)
print(f"  C1={c1} C2={c2} C3={c3} sumfree P,Q={P.sumfree()},{Q.sumfree()} reduced={P.reduced()},{Q.reduced()} VI P,Q={vi(P)},{vi(Q)}")
print(f"  |M| P,Q={len(P.M)},{len(Q.M)} |D|={len(P.D)},{len(Q.D)} |[W,y]|={pp.n},{pq.n} ranks={pp.ranknums()},{pq.ranknums()}")
print(f"  iso P~Q={isomorphic(pp,pq)} iso P ~ C3xP0={isomorphic(pp, product(chain(3), p0))} P0 ranks={p0.ranknums()}")
print(f"  local gluings P->Q: {len(local_gluings(P,Q))}")
