REQ-218 reproduction (Python 3.9, sympy 1.14, numpy). Run from this folder.

core.py              rank rows W_k(alpha) of small shapes (direct Euler product), kernel K_beta(k,r)
wy.py                exact integer check of the centre-outward partial-sum criterion (Section 2), k <= kmax
                     usage: python3 wy.py "(4,4)" 60
symb.py              certificate for all k: partial sums as polynomials in k, shift k=b+2+h,
                     nonnegative coefficients; exact check for 2<=k<=k0+2. usage: python3 symb.py "(5,3)"
sanity.py            symbolic kernel polynomials vs exact kernel values
scan_symb.py         certify every core of mass N1..N2:  python3 scan_symb.py 1 7 cert_1_7.jsonl ;
                     python3 scan_symb.py 8 12 cert_8_12.jsonl
scan_onecolour.py    certify one-colour cores (a): python3 scan_onecolour.py 13 40 cert_onecolour.jsonl
                     (a<=12 are contained in the mass scans)
scan_wy.py           integer-only criterion scan (independent of sympy) for all cores of mass <= N, k <= kmax
random_test.py       brute-force kernel preservation on 900 random LC inputs + internal-zero examples
twocolour_float.py   all (a,b), a,b<=N, float64 Euler product, unimodality and LC: python3 twocolour_float.py 200 > tc200.json
burnside.py          exact rank rows for shapes with small parts via slot-Burnside (verified vs core.py)
fam_scan.py          family scans with burnside.py: families 3m 4m 5m 6m 3m1j 3m2l 4m1j 3mbig 4mbig le3massLO-HI
r0_test.py          criterion with index 0 allowed
