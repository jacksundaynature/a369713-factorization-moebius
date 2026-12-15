from fractions import Fraction
import json, sys
def berlekamp_massey(s):
    s=[Fraction(x) for x in s]
    C=[Fraction(1)]; B=[Fraction(1)]; L=0; m=1; b=Fraction(1)
    for n in range(len(s)):
        d=s[n]+sum(C[i]*s[n-i] for i in range(1,L+1))
        if d==0: m+=1; continue
        T=C[:]; coef=d/b
        C=C+[Fraction(0)]*(len(B)+m-len(C))
        for i in range(len(B)): C[i+m]-=coef*B[i]
        if 2*L<=n: L=n+1-L; B=T; b=d; m=1
        else: m+=1
    return C[:L+1], L
if __name__=='__main__':
    f=sys.argv[1]; start=int(sys.argv[2]) if len(sys.argv)>2 else 0
    seq=[json.loads(l)['M'] for l in open(f)][start:]
    C,L=berlekamp_massey(seq)
    print(f, 'terms',len(seq),'L',L, 'reliable' if 2*L+2<=len(seq) else 'NOT-reliable')
    print('denominator coeffs', [str(c) for c in C])
