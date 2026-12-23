# lower-cover counts of the coatoms: U(T) (several value types) vs down(Z) (Z=[{pp,p^3q^2}] / [{pp,p^3qr}], generic values)
exec(open('graph_core.py').read())
def colc(I,top):
    lc=[set() for _ in I.E]
    for a,S in enumerate(I.G):
        for b in S: lc[b].add(a)
    t=I.ix[key(top)];return sorted(len(lc[v]) for v in lc[t])
for nm,Ts,Zs in (('a4b2',[[2,2,2,2,3,3],[5,5,5,5,7,7],[10,10,10,10,13,13]],[([10]*5+[13,13],[20,56]),([7]*5+[9,9],[14,39])]),
                 ('a4bc',[[3,3,3,3,4,5],[5,5,5,5,7,8],[10,10,10,10,13,17],[10,10,10,10,11,23]],[([10]*5+[13,17],[20,60]),([7]*5+[9,12],[14,42])])):
    for T in Ts:
        if not sumfree_reduced(T,[sum(T)]): print(nm,T,'not sum-free');continue
        U=Ivl(T,[sum(T)]);print(nm,'U(T)',T,'|U|',len(U.E),'coatom lower-cover counts',colc(U,[sum(T)]))
    for W,y in Zs:
        Z=Ivl(W,y);print(nm,'downZ',W,y,'|downZ|',len(Z.E),'coatom lower-cover counts',colc(Z,y))
