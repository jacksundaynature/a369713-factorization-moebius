"""moves.md Section 32: the formula Phi(z)=Phi0(z_G)+m*u'v'+psi(z_K) for a common member G=u^4v, tested on the isomorphisms of given pairs.
Phi0 is taken as the restriction of the isomorphism to the families below <G>; psi = isomorphism on simple kernel elements."""
from combo import *
from collections import Counter
def test(A,B,a,G,u,v):
    typeG=lambda g:contains(G,g) and Counter(g)[u]>=2
    uv=T((u,v));low={f for f in A.D if all(typeG(g) or g==uv for g in f) and contains_fam(f,G)}
    ok=0;bad=0
    for z in A.D:
        zG=T(g for g in z if typeG(g));m=sum(1 for g in z if g==uv);zK=[g for g in z if not typeG(g) and g!=uv]
        if zG and zG not in A.D: bad+=1;continue
        img=list(a[zG]) if zG else []
        img+=list(a[(uv,)])*m if m else []
        for g in zK:
            h=a[(g,)]
            if len(h)!=1: bad+=1;break
            img.append(h[0])
        else:
            if T(img)==a[z]: ok+=1
            else: bad+=1
    return ok,bad
def contains_fam(f,G): return True
if __name__=='__main__':
    B=Diag((5,18,18,18,18,31,31,31,31,31),(36,54,142));A=Diag((5,18,18,18,18,31,31,31,31,31,31),(36,54,62,111))
    for a in isos(B,A): print('2648902/3 (G-side first):',test(B,A,a,T((18,31,31,31,31)),31,18),'families',len(B.D))
    print('image of <uv>:',a[((18,31),)],' image of <G>:',a[((18,31,31,31,31),)])
