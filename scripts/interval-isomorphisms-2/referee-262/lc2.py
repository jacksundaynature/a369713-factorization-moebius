from core import *
mixed=set(); kinds=set()
for m in range(2,9):
    for lam in partitions(m):
        P=Poset([tuple(lam)])
        seen={}
        for i,z in enumerate(P.els):
            if rank(z)<2: continue
            seen.setdefault(frozenset(P.els[j] for j in P.down[i]),[]).append(z)
        for zs in seen.values():
            if len(zs)>=2:
                kinds.add(tuple(sorted(len(z) for z in zs)))
                mixed.add(tuple(sorted(canon(z) for z in zs)))
print('rank>=2 collisions, kinds (#monomials):',sorted(kinds))
print('classes up to recolouring of the group:',len(mixed))
for g in sorted(mixed): print(' ',g)
